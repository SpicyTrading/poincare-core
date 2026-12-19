/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Quotient.Pi
import PoincareCore.Part116
import PoincareCore.Part117
import PoincareCore.Part118
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qd Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zRi
    {a b w : Real} (hw : 0 < w) (hsep : a + w < b - w)
    (γ : Real × S1 → E2)
    (hγ : ContMDiff (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ γ)
    (hemb : ∀ t ∈ Icc a b,
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun q => γ (t, q)))
    (hleft : ∀ t ∈ Icc a (a + w), range (fun q => γ (t, q)) = range (fun q => γ (a, q)))
    (hright : ∀ t ∈ Icc (b - w) b, range (fun q => γ (t, q)) = range (fun q => γ (b, q))) :
    ∃ Q : Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
      Q '' range (fun q => γ (b, q)) = range (fun q => γ (a, q)) ∧
      ∃ S : Set E2, Qg S ∧
      ∃ D : Qi 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
          (Real × E2) (Real × E2) ∞,
        (∀ z, (D z).1 = z.1) ∧
        (∀ t x, t ≤ a + w / 4 → D (t, x) = (t, x)) ∧
        (∀ t x, b - w / 4 ≤ t → D (t, x) = (t, Q x)) ∧
        (∀ t x, x ∉ S → D (t, x) = (t, x)) ∧
        (∀ t ∈ Icc a b,
          D '' ({t} ×ˢ range (fun q => γ (t, q))) =
            {t} ×ˢ range (fun q => γ (a, q))) ∧
        D '' ((fun z : Real × S1 => (z.1, γ z)) '' (Icc a b ×ˢ univ)) =
          Icc a b ×ˢ range (fun q => γ (a, q)) := by
  have hab : a ≤ b := by linarith
  obtain ⟨θ, hθ, b7l, zRj, qyy, zRk⟩ :=
    mu6 hw hsep
  obtain ⟨Φ, hΦ0, hΦ, ⟨S, hS, bJO⟩, zRl⟩ :=
    zGs hab γ hγ hemb
  have zRm (t : Real) (ht : t ∈ Icc a b) :
      range (fun q => γ (θ t, q)) = range (fun q => γ (t, q)) := by
    rcases zRk t ht with ⟨htl, hθl⟩ | ⟨htr, hθr⟩ | hθt
    · exact (hleft _ hθl).trans (hleft _ htl).symm
    · exact (hright _ hθr).trans (hright _ htr).symm
    · rw [hθt]
  have himage (t : Real) (ht : t ∈ Icc a b) :
      Φ (θ t) '' range (fun q => γ (a, q)) = range (fun q => γ (t, q)) := by
    rw [← zRm t ht, ← range_comp]
    congr 1
    funext q
    exact zRl _ (b7l t) q
  have sO (t : Real) (ht : t ∈ Icc a b) :
      (Φ (θ t)).symm '' range (fun q => γ (t, q)) = range (fun q => γ (a, q)) := by
    rw [← himage t ht, ← image_comp]
    simp only [Function.comp_def, Diffeomorph.symm_apply_apply, image_id']
  have hΦm : ContMDiff (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × E2 => Φ z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.contMDiff
  have hΦi := Poincare.Manifold.eYp Φ hΦm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦi
  let D : Qi 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
      (Real × E2) (Real × E2) ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, (Φ (θ z.1)).symm z.2)
      invFun := fun z => (z.1, Φ (θ z.1) z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
    contMDiff_toFun := (contDiff_fst.prodMk
      (hΦi.contDiff.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk
      (hΦ.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd))).contMDiff }
  have iJm (t : Real) (ht : t ∈ Icc a b) :
      D '' ({t} ×ˢ range (fun q => γ (t, q))) =
        {t} ×ˢ range (fun q => γ (a, q)) := by
    ext z
    constructor
    · rintro ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩
      have hut : u = t := hu
      subst u
      exact ⟨rfl, sO t ht ▸ mem_image_of_mem (Φ (θ t)).symm hx⟩
    · rintro ⟨hz, hx⟩
      obtain ⟨x, hx, hxx⟩ := (sO t ht).symm ▸ hx
      refine ⟨(t, x), ⟨rfl, hx⟩, ?_⟩
      exact Prod.ext hz.symm hxx
  refine ⟨(Φ b).symm, ?_, S, hS, D, fun _ => rfl, ?_, ?_, ?_, iJm, ?_⟩
  · have := sO b ⟨hab, le_rfl⟩
    rwa [qyy b (by linarith)] at this
  · intro t x ht
    change (t, (Φ (θ t)).symm x) = (t, x)
    rw [zRj t ht]
    congr 1
    apply (Φ a).injective
    change Φ a ((Φ a).symm x) = Φ a x
    rw [(Φ a).apply_symm_apply, hΦ0]
  · intro t x ht
    change (t, (Φ (θ t)).symm x) = (t, (Φ b).symm x)
    rw [qyy t ht]
  · intro t x hx
    change (t, (Φ (θ t)).symm x) = (t, x)
    congr 1
    apply (Φ (θ t)).injective
    change Φ (θ t) ((Φ (θ t)).symm x) = Φ (θ t) x
    rw [(Φ (θ t)).apply_symm_apply, bJO _ _ hx]
  · ext z
    constructor
    · rintro ⟨_, ⟨⟨t, q⟩, ⟨ht, _⟩, rfl⟩, rfl⟩
      exact ⟨ht, sO t ht ▸ mem_image_of_mem (Φ (θ t)).symm (mem_range_self q)⟩
    · rintro ⟨ht, hx⟩
      obtain ⟨x, ⟨q, rfl⟩, hqx⟩ := (sO z.1 ht).symm ▸ hx
      refine ⟨(z.1, γ (z.1, q)), ⟨(z.1, q), ⟨ht, mem_univ _⟩, rfl⟩, ?_⟩
      exact Prod.ext rfl hqx
end Poincare.Manifold.kG
end
end
section
open Set Geometry amA
namespace PoincareMT.aY.acr
theorem abVj
    {X E : Type*} [Qe X]
    [Qa E] [Qc ℝ E]
    {N S : Set X} (hSN : S ⊆ N)
    (G : Qb X E) (a b : E →ᴬ[ℝ] ℝ) (v : E)
    (hav : a.contLinear v = 0) (hbv : b.contLinear v = 1)
    (hN : ∀ y ∈ G.source, y ∈ N ↔ 0 ≤ a (G y) ∧ 0 ≤ b (G y))
    (hS : ∀ y ∈ G.source, y ∈ S ↔ b (G y) = 0 ∧ 0 ≤ a (G y))
    (x : S) (hx : (x : X) ∈ G.source) :
    ∃ c : Qb (S × Ico (0 : ℝ) 1) N,
      aeM x ∈ c.source ∧
        ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hSN y := by
  have rnL (z : E) (t : ℝ) : a (z + t • v) = a z := by
    simpa only [vadd_eq_add, map_smul, hav, smul_zero, zero_vadd, zero_add, add_comm]
      using a.map_vadd z (t • v)
  have gXG (z : E) (t : ℝ) : b (z + t • v) = b z + t := by
    simpa only [vadd_eq_add, map_smul, hbv, smul_eq_mul, mul_one, add_comm]
      using b.map_vadd z (t • v)
  let project : E → E := fun z => z + (-b z) • v
  have aAt : Qf project := continuous_id.add (b.continuous.neg.smul continuous_const)
  have hpA (z : E) : a (project z) = a z := rnL z (-b z)
  have hpB (z : E) : b (project z) = 0 := by
    change b (z + (-b z) • v) = 0
    rw [gXG]
    exact add_neg_cancel _
  let f : S × Ico (0 : ℝ) 1 → E := fun z => G z.1 + (z.2 : ℝ) • v
  let A : Set (S × Ico (0 : ℝ) 1) := {z | (z.1 : X) ∈ G.source}
  have hA : IsOpen A := G.open_source.preimage (continuous_subtype_val.comp continuous_fst)
  have hf : Qh f A :=
    (G.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
      (fun _ hz => hz)).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const).continuousOn
  let D : TopologicalSpace.Opens (S × Ico (0 : ℝ) 1) :=
    ⟨A ∩ f ⁻¹' G.target, hf.isOpen_inter_preimage hA G.open_target⟩
  let W0 : Set N := (Subtype.val : N → X) ⁻¹' G.source
  have hW0 : IsOpen W0 := G.open_source.preimage continuous_subtype_val
  have hG0 : Qh (fun y : N => G y) W0 :=
    G.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy)
  let W1 : Set N := W0 ∩ (fun y : N => project (G y)) ⁻¹' G.target
  have hW1 : IsOpen W1 :=
    (aAt.continuousOn.comp hG0 (mapsTo_univ _ _)).isOpen_inter_preimage hW0 G.open_target
  let W : TopologicalSpace.Opens N :=
    ⟨W1 ∩ (fun y : N => b (G y)) ⁻¹' Iio 1,
      (b.continuous.continuousOn.comp (hG0.mono inter_subset_left)
        (mapsTo_univ _ _)).isOpen_inter_preimage hW1 isOpen_Iio⟩
  have aO8 (z : S) (hz : (z : X) ∈ G.source) : b (G z) = 0 :=
    ((hS z hz).mp z.property).1
  have hfN (z : D) : G.symm (f z) ∈ N := by
    apply (hN _ (G.map_target z.property.2)).mpr
    rw [G.right_inv z.property.2]
    exact ⟨(rnL _ _).symm ▸ ((hS z.val.1 z.property.1).mp z.val.1.property).2,
      by
        change 0 ≤ b (G z.val.1 + (z.val.2 : ℝ) • v)
        rw [gXG, aO8 z.val.1 z.property.1, zero_add]
        exact z.val.2.property.1⟩
  have hfW (z : D) : (⟨G.symm (f z), hfN z⟩ : N) ∈ W := by
    have jU : G (G.symm (f z)) = f z := G.right_inv z.property.2
    refine ⟨⟨G.map_target z.property.2, ?_⟩, ?_⟩
    · change project (G (G.symm (f z))) ∈ G.target
      rw [jU]
      have hp : project (f z) = G z.val.1 := by
        dsimp only [project, f]
        rw [gXG, aO8 z.val.1 z.property.1, zero_add]
        simp only [neg_smul]
        abel
      rw [hp]
      exact G.map_source z.property.1
    · change b (G (G.symm (f z))) < 1
      rw [jU]
      change b (G z.val.1 + (z.val.2 : ℝ) • v) < 1
      rw [gXG, aO8 z.val.1 z.property.1, zero_add]
      exact z.val.2.property.2
  have hpS (y : W) : G.symm (project (G y.val)) ∈ S := by
    apply (hS _ (G.map_target y.property.1.2)).mpr
    rw [G.right_inv y.property.1.2, hpB, hpA]
    exact ⟨rfl, ((hN y.val y.property.1.1).mp y.val.property).1⟩
  have htI (y : W) : b (G y.val) ∈ Ico (0 : ℝ) 1 :=
    ⟨((hN y.val y.property.1.1).mp y.val.property).2, y.property.2⟩
  have hgD (y : W) :
      (⟨G.symm (project (G y.val)), hpS y⟩, ⟨b (G y.val), htI y⟩) ∈ D := by
    refine ⟨G.map_target y.property.1.2, ?_⟩
    change G (G.symm (project (G y.val))) + b (G y.val) • v ∈ G.target
    rw [G.right_inv y.property.1.2]
    have hp : project (G y.val) + b (G y.val) • v = G y.val := by
      dsimp only [project]
      simp only [neg_smul]
      abel
    rw [hp]
    exact G.map_source y.property.1.1
  let F : D ≃ₜ W :=
    { toFun := fun z => ⟨⟨G.symm (f z), hfN z⟩, hfW z⟩
      invFun := fun y =>
        ⟨(⟨G.symm (project (G y.val)), hpS y⟩, ⟨b (G y.val), htI y⟩), hgD y⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          change G.symm (project (G (G.symm (f z)))) = z.val.1
          rw [G.right_inv z.property.2]
          have hp : project (f z) = G z.val.1 := by
            dsimp only [project, f]
            rw [gXG, aO8 z.val.1 z.property.1, zero_add]
            simp only [neg_smul]
            abel
          rw [hp, G.left_inv z.property.1]
        · apply Subtype.ext
          change b (G (G.symm (f z))) = (z.val.2 : ℝ)
          rw [G.right_inv z.property.2]
          change b (G z.val.1 + (z.val.2 : ℝ) • v) = _
          rw [gXG, aO8 z.val.1 z.property.1, zero_add]
      right_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        change G.symm (G (G.symm (project (G y.val))) + b (G y.val) • v) = y.val
        rw [G.right_inv y.property.1.2]
        have hp : project (G y.val) + b (G y.val) • v = G y.val := by
          dsimp only [project]
          simp only [neg_smul]
          abel
        rw [hp, G.left_inv y.property.1.1]
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact G.symm.continuousOn.comp_continuous
          (hf.comp_continuous continuous_subtype_val (fun z => z.property.1))
          (fun z => z.property.2)
      continuous_invFun := by
        have hGy : Qf (fun y : W => G y.val) :=
          G.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) (fun y => y.property.1.1)
        apply Continuous.subtype_mk
        exact (G.symm.continuousOn.comp_continuous (aAt.comp hGy)
          (fun y => y.property.1.2)).subtype_mk _ |>.prodMk
            ((b.continuous.comp hGy).subtype_mk _) }
  have hxD : aeM x ∈ D := by
    refine ⟨hx, ?_⟩
    change G x + (0 : ℝ) • v ∈ G.target
    simpa only [zero_smul, add_zero] using G.map_source hx
  let d0 : D := ⟨aeM x, hxD⟩
  let iD := D.openPartialHomeomorphSubtypeCoe ⟨d0⟩
  let iW := W.openPartialHomeomorphSubtypeCoe ⟨F d0⟩
  let c := iD.symm.trans (F.toOpenPartialHomeomorph.trans iW)
  have hcS : c.source = (D : Set (S × Ico (0 : ℝ) 1)) := by
    simp only [c, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source,
      show iW.source = univ from rfl, preimage_univ, inter_univ]
    exact D.openPartialHomeomorphSubtypeCoe_target ⟨d0⟩
  refine ⟨c, hcS.symm ▸ hxD, ?_⟩
  intro y hy
  have hyD : aeM y ∈ D := hcS.subset hy
  let dy : D := ⟨aeM y, hyD⟩
  have hiD : iD.symm (aeM y) = dy := iD.left_inv (mem_univ dy)
  apply Subtype.ext
  change ((F (iD.symm (aeM y))).val : X) = y
  rw [hiD]
  change G.symm (G y + (0 : ℝ) • v) = y
  rw [zero_smul, add_zero]
  exact G.left_inv (show (y : X) ∈ G.source from hyD.1)
theorem abVg
    {X E : Type*} [Qe X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {N S : Set X} (hSN : S ⊆ N)
    (G : Qb X E) (psi lambda : E →ᴬ[ℝ] ℝ) (w v : E)
    (hpw : psi.contLinear w = 1) (hpv : psi.contLinear v = 0)
    (hlv : lambda.contLinear v = 1)
    (hN : ∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y))
    (hS : ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (x : S) (hx : (x : X) ∈ G.source) :
    ∃ c : Qb (S × Ico (0 : ℝ) 1) N,
      aeM x ∈ c.source ∧
        ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hSN y := by
  let w' := w - lambda.contLinear w • v
  have hpw' : psi.contLinear w' = 1 := by
    simp only [w', map_sub, map_smul, hpv, smul_zero, sub_zero, hpw]
  have hlw' : lambda.contLinear w' = 0 := by
    simp only [w', map_sub, map_smul, hlv, smul_eq_mul, mul_one, sub_self]
  obtain ⟨H, _, _, _, _, afR, _, n8⟩ :=
    psi.gWF lambda w' v hpw' hlw' hpv hlv
  let K := G.transHomeomorph H.symm
  have hKN (y : X) (hy : y ∈ K.source) :
      y ∈ N ↔ 0 ≤ psi (K y) ∧ 0 ≤ lambda (K y) := by
    rw [hN y hy]
    exact (show (0 ≤ psi (H.symm (G y)) ∧ 0 ≤ lambda (H.symm (G y))) ↔
      0 ≤ psi (G y) from by simpa only [H.apply_symm_apply] using afR (H.symm (G y))).symm
  have hKS (y : X) (hy : y ∈ K.source) :
      y ∈ S ↔ lambda (K y) = 0 ∧ 0 ≤ psi (K y) := by
    rw [hS y hy]
    exact (show (lambda (H.symm (G y)) = 0 ∧ 0 ≤ psi (H.symm (G y))) ↔
      (psi (G y) = 0 ∧ lambda (G y) ≤ 0) from by
        simpa only [H.apply_symm_apply] using n8 (H.symm (G y))).symm
  exact abVj hSN K psi lambda v hpv hlv hKN hKS x hx
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem abUQ
    {X E ι : Type*} [Qe X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb X E)
    (p : ℝ) [Fact (0 < p)] {R : Set X} (q : R → AddCircle p)
    {a b theta d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (lX : theta = a ∨ theta = b) (hd : (d : AddCircle p) = (theta : AddCircle p))
    (psi ell : E →ᴬ[ℝ] ℝ) (u v : E) (T : Qb X E)
    (hpu : psi.contLinear u = 1) (hlv : ell.contLinear v = 1)
    (hpv : psi.contLinear v = 0) {x : X} (hx : x ∈ T.source)
    (hpx : psi (T x) = 0) (hlx : ell (T x) = 0)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    (hR : ∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y))
    (hB : ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0)
    (hq : ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : AddCircle p)) :
    ∃ (lambda : E →ᴬ[ℝ] ℝ) (G : Qb X E),
      x ∈ G.source ∧ G.source ⊆ T.source ∧ psi (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      (∀ y ∈ G.source, psi (T y) = 0 → ell (T y) = 0 → G y = T y) ∧
      (∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          0 ≤ psi (G y)) ∧
      (∀ y ∈ G.source,
        (y ∈ frontier R ∧ ∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ = (theta : AddCircle p)) ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  classical
  let m := min a (min (p - b) (b - a))
  let eta := m / 2
  have hm : 0 < m := lt_min ha (lt_min (sub_pos.mpr hb) (sub_pos.mpr hab))
  have jh : 0 < eta := half_pos hm
  have dEX : eta < m := half_lt_self hm
  have hea : eta < a := dEX.trans_le (min_le_left _ _)
  have heb : eta < p - b :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rny : eta < b - a :=
    dEX.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let W : Set E := ell ⁻¹' Ioo (-eta) eta
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let T' := T.trans I
  have hxT : x ∈ T'.source := by
    refine ⟨hx, ?_⟩
    change ell (T x) ∈ Ioo (-eta) eta
    rw [hlx]
    exact ⟨neg_neg_of_pos jh, jh⟩
  have hI : I ∈ jz E :=
    ⟨adV (ContinuousAffineMap.id ℝ E) hW,
      adV (ContinuousAffineMap.id ℝ E) hW⟩
  have hT' (i : ι) : (e i).symm.trans T' ∈ jz E := by
    simpa only [T', OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hT i) hI
  let eps : ℝ := if theta = a then 1 else -1
  have oQ : eps = 1 ∨ eps = -1 := by unfold eps; split_ifs <;> simp
  have jYF : eps * eps = 1 := by rcases oQ with h | h <;> rw [h] <;> norm_num
  have m7T : eps ≠ 0 := by rcases oQ with h | h <;> rw [h] <;> norm_num
  let lambda : E →ᴬ[ℝ] ℝ := eps • ell
  have gcN (z : E) : lambda z = 0 ↔ ell z = 0 := by
    change eps * ell z = 0 ↔ _
    simp only [mul_eq_zero, m7T, false_or]
  have koZ : lambda.contLinear (eps • v) = 1 := by
    change eps * ell.contLinear (eps • v) = 1
    rw [map_smul, smul_eq_mul, hlv, mul_one, jYF]
  have c4G : psi.contLinear (eps • v) = 0 := by rw [map_smul, hpv, smul_zero]
  have hrep (y : X) (hy : y ∈ T'.source) : ell (T' y) + theta ∈ Ico (0 : ℝ) p := by
    have hyW : ell (T' y) ∈ Ioo (-eta) eta := hy.2
    rcases lX with rfl | rfl
    · constructor <;> linarith [hyW.1, hyW.2]
    · constructor <;> linarith [hyW.1, hyW.2]
  have hq' (y : R) (hy : (y : X) ∈ T'.source) :
      q y = ((ell (T' y) + theta : ℝ) : AddCircle p) := by
    change q y = ((ell (T y) + theta : ℝ) : AddCircle p)
    rw [hq y hy.1, AddCircle.coe_add, hd, ← AddCircle.coe_add]
  have cYQ (y : R) (hy : (y : X) ∈ T'.source) :
      q y ∈ AddCircle.nV p a b ↔ 0 ≤ lambda (T' y) := by
    rw [hq' y hy, AddCircle.dve p ha.le hb (hrep y hy)]
    have hyW : ell (T' y) ∈ Ioo (-eta) eta := hy.2
    change (a ≤ ell (T' y) + theta ∧ ell (T' y) + theta ≤ b) ↔ 0 ≤ eps * ell (T' y)
    rcases lX with rfl | rfl
    · simp only [eps, if_true, one_mul]
      constructor
      · intro h; linarith [h.1]
      · intro h; constructor <;> linarith [hyW.2]
    · have hne : theta ≠ a := ne_of_gt hab
      simp only [eps, if_neg hne, neg_one_mul]
      constructor
      · intro h; linarith [h.2]
      · intro h; constructor <;> linarith [hyW.1]
  have ajO (y : R) (hy : (y : X) ∈ T'.source) :
      q y = (theta : AddCircle p) ↔ lambda (T' y) = 0 := by
    have m7U : theta ∈ Ico (0 : ℝ) (0 + p) := by
      rcases lX with rfl | rfl <;> constructor <;> linarith
    have hyI : ell (T' y) + theta ∈ Ico (0 : ℝ) (0 + p) := by
      simpa only [zero_add] using hrep y hy
    rw [hq' y hy, AddCircle.coe_eq_coe_iff_of_mem_Ico hyI m7U, gcN]
    exact add_eq_right
  obtain ⟨G, hGs, hG, hfix, afR, hold, hnew⟩ :=
    rnz e T' hT' psi lambda u (eps • v) hpu koZ c4G
  have cgl : G.source ⊆ T.source := fun _ hy => (hGs.subset hy).1
  have dZZ : psi (T' x) = 0 := hpx
  have iZx : lambda (T' x) = 0 := (gcN _).mpr hlx
  have hdomain (y : X) (hy : y ∈ T'.source) :
      (∃ hyR : y ∈ R, q ⟨y, hyR⟩ ∈ AddCircle.nV p a b) ↔
        0 ≤ psi (T' y) ∧ 0 ≤ lambda (T' y) := by
    constructor
    · rintro ⟨hyR, hqR⟩
      exact ⟨(hR y hy.1).mp hyR, (cYQ ⟨y, hyR⟩ hy).mp hqR⟩
    · rintro ⟨hp, hl⟩
      have hyR := (hR y hy.1).mpr hp
      exact ⟨hyR, (cYQ ⟨y, hyR⟩ hy).mpr hl⟩
  refine ⟨lambda, G, hGs.symm.subset hxT, cgl, ?_, hG, ?_, ?_, ?_, ?_⟩
  · rw [hfix x dZZ iZx]
    exact dZZ
  · intro y _ hp hl
    exact hfix y hp ((gcN _).mpr hl)
  · intro y hy
    exact (hdomain y (hGs.subset hy)).trans (afR y)
  · intro y hy
    have hy' := hGs.subset hy
    rw [hB y hy'.1, hdomain y hy']
    have aap : psi (T y) = psi (T' y) := rfl
    rw [aap]
    exact (show (psi (T' y) = 0 ∧ 0 ≤ psi (T' y) ∧ 0 ≤ lambda (T' y)) ↔
      psi (T' y) = 0 ∧ 0 ≤ lambda (T' y) from
        ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.ge, h.2⟩⟩).trans (hold y)
  · intro y hy
    have hy' := hGs.subset hy
    apply Iff.trans _ (hnew y)
    constructor
    · rintro ⟨hyR, hqR⟩
      exact ⟨(ajO ⟨y, hyR⟩ hy').mp hqR, (hR y hy'.1).mp hyR⟩
    · rintro ⟨hl, hp⟩
      have hyR := (hR y hy'.1).mpr hp
      exact ⟨hyR, (ajO ⟨y, hyR⟩ hy').mpr hl⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X E F ι : Type*} [Qe X] [T2Space X] [LocallyCompactSpace X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem rpR
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : E × ℝ → X)
    (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : J.space ×ˢ Icc (-r) r => c z))
    (hopen : IsOpen (c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2))))
    (w : E → ℝ) (hw : fF w J.space) :
    ∃ (g : C(X, ℝ)) (C : Set X), Qg C ∧
      C ⊆ c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2)) ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ J.space, ∀ t ∈ Icc (-(r / 4)) (r / 4), g (c (x, t)) = w x) ∧
      (∀ x, x ∉ C → g x = 0) := by
  classical
  let S := J.space ×ˢ Icc (-r) r
  let U := c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2))
  have cQ : J.space ×ˢ Ioo (-(r / 2)) (r / 2) ⊆ S := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, by dsimp only at ht ⊢; constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨q, cph, hqc, hqS, dhv, akv⟩ :=
    ab0c e lV hc hi hopen (image_mono cQ)
  have hqJ (y : X) (hy : y ∈ U) : (q y).1 ∈ J.space := (hqS hy).1
  obtain ⟨v, N, hN, hJN, bY1, hvw⟩ := hw.dYf
  let f := fun y : X => v (q y).1
  have hfc : Qh f U :=
    bY1.continuousOn.comp hqc.fst (fun y hy => hJN (hqJ y hy))
  have asx (i : ι) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U) := by
    let T := (e i).target ∩ (e i).symm ⁻¹' U
    have hT : IsOpen T :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hopen
    let a := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
    have hp := (adV a isOpen_univ).comp (akv i)
    rw [preimage_univ, inter_univ] at hp
    exact (bY1.comp hp).mono hT (fun y hy => ⟨hy, hJN (hqJ _ hy.2)⟩)
  let A := c '' (J.space ×ˢ Icc (-(r / 4)) (r / 4))
  have hAS : J.space ×ˢ Icc (-(r / 4)) (r / 4) ⊆ S := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, by dsimp only at ht ⊢; constructor <;> linarith [ht.1, ht.2]⟩
  have hA : Qg A :=
    ((J.adC hJ).prod isCompact_Icc).image_of_continuousOn
      (hc.continuousOn.mono hAS)
  have hAU : A ⊆ U := by
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact ⟨(x, t), ⟨hx, by dsimp only at ht ⊢; constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩
  obtain ⟨b, hb⟩ := hA.bddAbove_image (hfc.mono hAU).abs
  have hbound (y : X) (hy : y ∈ A) : |f y| ≤ max b 0 + 1 := by
    have h := hb (mem_image_of_mem _ hy)
    have hm := le_max_left b 0
    linarith
  obtain ⟨g, C, hC, hCU, hgc, abw, hgf, aUM, aLD⟩ :=
    OpenPartialHomeomorph.m85 e lV hcover
      hA hopen hAU hfc asx (show 0 < max b 0 + 1 by positivity) hbound
  refine ⟨⟨g, hgc⟩, C, hC, hCU, abw, ?_, aLD⟩
  intro x hx t ht
  change g (c (x, t)) = w x
  rw [hgf (show c (x, t) ∈ A from ⟨(x, t), ⟨hx, ht⟩, rfl⟩)]
  change v (q (c (x, t))).1 = w x
  rw [cph (hAS (show (x, t) ∈ J.space ×ˢ Icc (-(r / 4)) (r / 4) from ⟨hx, ht⟩))]
  exact hvw hx
theorem abZ5
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : E × ℝ → X)
    (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : J.space ×ˢ Icc (-r) r => c z))
    (hopen : IsOpen (c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2))))
    (w : E → ℝ × ℝ) (hw : fF w J.space) :
    ∃ (W : C(X, Fin 3 → ℝ)) (C : Set X), Qg C ∧
      C ⊆ c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2)) ∧
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ J.space, ∀ t ∈ Icc (-(r / 4)) (r / 4),
        W (c (x, t)) = ![(w x).1, (w x).2, 0]) ∧
      (∀ x, W x 2 = 0) ∧ (∀ x, x ∉ C → W x = 0) := by
  obtain ⟨g₀, C₀, hC₀, lo4, ab0d, ab0e, ab0f⟩ :=
    rpR e lV hcover J hJ hr c hc hi hopen
      (fun x => (w x).1) (hw.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)
  obtain ⟨g₁, C₁, hC₁, lo6, ab0g, ab0h, ab0i⟩ :=
    rpR e lV hcover J hJ hr c hc hi hopen
      (fun x => (w x).2) (hw.postcomp (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
  let W : C(X, Fin 3 → ℝ) := ⟨fun x => ![g₀ x, g₁ x, 0], by
    apply continuous_pi
    intro j
    fin_cases j
    · exact g₀.continuous
    · exact g₁.continuous
    · exact continuous_const⟩
  refine ⟨W, C₀ ∪ C₁, hC₀.union hC₁, union_subset lo4 lo6, ?_, ?_,
    fun _ => rfl, ?_⟩
  · intro i
    apply k7.pi (e i).open_target
    intro j
    fin_cases j
    · exact ab0d i
    · exact ab0g i
    · exact adV (ContinuousAffineMap.const ℝ F (0 : ℝ))
        (e i).open_target
  · intro x hx t ht
    change ![g₀ (c (x, t)), g₁ (c (x, t)), 0] = ![(w x).1, (w x).2, 0]
    rw [ab0e x hx t ht, ab0h x hx t ht]
  · intro x hx
    change ![g₀ x, g₁ x, 0] = 0
    rw [ab0f x (fun h => hx (Or.inl h)), ab0i x (fun h => hx (Or.inr h))]
    ext j
    fin_cases j <;> rfl
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem qSh
    {P : Type*} [Qa P] [Qc ℝ P] [FiniteDimensional ℝ P]
    {f : P × ℝ → P × ℝ} {A : Set P} {r : ℝ} (hr : 0 < r)
    (hA : (0 : P) ∈ interior A)
    (hf : fF f (A ×ˢ Icc (0 : ℝ) r))
    (hfi : InjOn f (A ×ˢ Icc (0 : ℝ) r)) (hf0 : f 0 = 0)
    (hfpos : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, 0 ≤ (f z).2)
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0) :
    ∃ H : Qb (P × ℝ) (P × ℝ),
      H.source = interior (A ×ˢ Icc (-r) r) ∧ (0 : P × ℝ) ∈ H.source ∧ H 0 = 0 ∧
      k7 H H.source ∧ k7 H.symm H.target ∧
      (∀ z, H z = dIc f z) ∧
      (∀ z ∈ H.source, 0 ≤ (H z).2 ↔ 0 ≤ z.2) ∧
      ∀ z ∈ H.source, 0 ≤ z.2 → H z = f z := by
  let F := dIc f
  let S := A ×ˢ Icc (-r) r
  have hF : fF F S := acuW hf hfzero
  have hFi : InjOn F S := acuV hfi hfpos hfzero
  obtain ⟨D, hD, bvi⟩ := hF.akI hFi
  obtain ⟨p, hp, anH⟩ := hD.symm
  have hpf (z : P × ℝ) (hz : z ∈ S) : p (F z) = z := by
    have hh := anH (D ⟨z, hz⟩)
    rw [D.symm_apply_apply] at hh
    exact (congrArg p (bvi ⟨z, hz⟩)).symm.trans hh.symm
  have hlocal : k7 F (interior S) :=
    hF.c4Q isOpen_interior subset_rfl
  have hopen : IsOpen (F '' interior S) := hlocal.nb2 rfl (hFi.mono interior_subset)
  let H : Qb (P × ℝ) (P × ℝ) := {
    toFun := F
    invFun := p
    source := interior S
    target := F '' interior S
    map_source' := fun z hz => mem_image_of_mem F hz
    map_target' := by rintro _ ⟨z, hz, rfl⟩; rw [hpf z (interior_subset hz)]; exact hz
    left_inv' := fun z hz => hpf z (interior_subset hz)
    right_inv' := by rintro _ ⟨z, hz, rfl⟩; rw [hpf z (interior_subset hz)]
    continuousOn_toFun := hF.continuousOn.mono interior_subset
    continuousOn_invFun := hp.continuousOn.mono (image_mono interior_subset)
    open_source := isOpen_interior
    open_target := hopen }
  refine ⟨H, rfl, ?_, ?_, hlocal, H.ftI hlocal,
    fun _ => rfl, fun z hz => nfC hfpos hfzero (interior_subset hz),
    fun _ _ hz => e1h f hz⟩
  · change (0 : P × ℝ) ∈ interior (A ×ˢ Icc (-r) r)
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hA, neg_lt_zero.mpr hr, hr⟩
  · exact (e1h f le_rfl).trans hf0
end PoincareMT.aY
end
section
open Set Geometry Filter Topology
open scoped Topology
namespace PoincareMT.aY
theorem acsD
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hG : G.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : Set X) (rim : Set E) (lW : Qg rim)
    (hGs : G.space = {z | z ∈ K.space ∧ g z ∈ S})
    (fq : ∀ x ∈ G.space ∩ rim,
      Nonempty (aes e S (g '' K.space) (g x) true)) :
    ∃ (U : Set E) (lines : Finset (AffineSubspace ℝ E)),
      IsOpen U ∧ rim ⊆ U ∧
      (∀ A ∈ lines, Module.finrank ℝ A.direction ≤ 1) ∧
      ∀ x ∈ G.space ∩ U, ∃ A ∈ lines, x ∈ A := by
  classical
  have hlocal (x : ↑(G.space ∩ rim)) : ∃ (U : Set E) (A : AffineSubspace ℝ E),
      IsOpen U ∧ (x : E) ∈ U ∧ Module.finrank ℝ A.direction ≤ 1 ∧ G.space ∩ U ⊆ A := by
    obtain ⟨C⟩ := fq x x.property
    obtain ⟨d, q, hd, hxq, _, iJ⟩ := rz0
      K hK hg hgi C.chart C.compatible C.coordinates C.bwO
      (by simpa using C.bnu) (by simpa using C.bpz)
      ⟨x, (hGs.subset x.property.1).1⟩ C.a3y C.bnt C.center_zero
    obtain ⟨u, _, acP⟩ := hd.gSE hxq
    have w8 : ∀ᶠ z in 𝓝 (x : E), z ∈ G.space → z ∈ affineSpan ℝ ({(x : E), u} : Set E) := by
      filter_upwards [iJ, acP] with z hz hz' hzG
      apply convexHull_subset_affineSpan _
      simpa only [convexHull_pair] using hz'.mp (hz.mp (by simpa only [hGs, mem_ofPred_eq] using hzG))
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp w8
    refine ⟨U, affineSpan ℝ ({(x : E), u} : Set E), hU, hxU, ?_, ?_⟩
    · rw [direction_affineSpan]
      exact (collinear_pair ℝ (x : E) u).finrank_le_one
    · exact fun z hz => hUsub hz.2 hz.1
  choose U A hU hxU bXi hcover using hlocal
  have b4Q := (G.adC hG).isClosed
  have hcompact : Qg (G.space ∩ rim) := lW.inter_left b4Q
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let W : Set E := (⋃ x ∈ I, U x) ∪ G.spaceᶜ
  refine ⟨W, I.image A, (isOpen_iUnion fun x => isOpen_iUnion fun _ => hU x).union
    b4Q.isOpen_compl, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxG : x ∈ G.space
    · exact Or.inl (hI ⟨hxG, hx⟩)
    · exact Or.inr hxG
  · intro L hL
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hL
    exact bXi x
  · intro x hx
    rcases hx.2 with hxU | hxG
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxU
      exact ⟨A y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hcover y ⟨hx.1, hxy⟩⟩
    · exact (hxG hx.1).elim
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsx
    {E X V ι : Type*} [Qa E] [Qc ℝ E]
    [Qe X] [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V]
    [DecidableEq E]
    {e : ι → Qb X V}
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N.aqi K)
    (g : E → X)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V) ∧
      (K.jZ p).n9 (B ∘ g)) :
    ∀ p ∈ N.vertices, ∃ B : Qb X V,
      MapsTo g (N.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V) ∧
      (N.jZ p).n9 (B ∘ g) := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := K.aYl hK
    (hNK.aaN.subset (N.vertices_subset_space hp))
  obtain ⟨q, hqa⟩ := K.nonempty_of_mem_faces ha
  obtain ⟨B, hmap, hB, n8⟩ := ac6 q (K.ala ha hqa)
  have aor : ∀ s ∈ (N.jZ p).faces, ∃ t ∈ (K.jZ q).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hNK.bDU (insert p s) hs.2
    have hpt : p ∈ convexHull ℝ (t : Set E) := hst (subset_convexHull ℝ _ (by simp))
    have hqt : q ∈ t := K.aIr ha ht hpa hpt hqa
    exact ⟨t, ⟨ht, by simpa only [Finset.insert_eq_of_mem hqt] using ht⟩,
      (convexHull_mono (Finset.subset_insert p s)).trans hst⟩
  refine ⟨B, ?_, hB, n8.cVI aor⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := aor s hs
  exact hmap ((K.jZ q).convexHull_subset_space ht (hst hxs))
theorem acsy
    {E X V ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qb X V} {g : E → X} {mark : Set X}
    (K M N L : SimplicialComplex ℝ E) (hNK : N.aqi K)
    (hLN : L ≤ N) (hLs : L.space = M.space)
    (abp : ∀ s ∈ K.faces, s ∉ M.faces →
      ∃ (B : Qb X V) (A : E →ᴬ[ℝ] V),
        (∀ i, (e i).symm.trans B ∈ jz V) ∧
        Disjoint B.source mark ∧ MapsTo g (convexHull ℝ (s : Set E)) B.source ∧
        EqOn (B ∘ g) A (convexHull ℝ (s : Set E))) :
    ∀ s ∈ N.faces, s ∉ L.faces →
      ∃ (B : Qb X V) (A : E →ᴬ[ℝ] V),
        (∀ i, (e i).symm.trans B ∈ jz V) ∧
        Disjoint B.source mark ∧ MapsTo g (convexHull ℝ (s : Set E)) B.source ∧
        EqOn (B ∘ g) A (convexHull ℝ (s : Set E)) := by
  intro s hs hsL
  obtain ⟨t, ht, hst⟩ := hNK.bDU s hs
  have htM : t ∉ M.faces := by
    intro htM
    obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
      (Finset.coe_nonempty.mpr (N.nonempty_of_mem_faces hs)).convexHull
    exact hsL (N.bNj L hLN hs hxs
      (hLs.symm.subset (M.convexHull_subset_space htM (hst (intrinsicInterior_subset hxs)))))
  obtain ⟨B, A, hB, hmark, hmap, hA⟩ := abp t ht htM
  exact ⟨B, A, hB, hmark, hmap.mono_left hst, hA.mono hst⟩
theorem acsB
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K M : SimplicialComplex ℝ E) (hMK : M ≤ K)
    {z : E → ℝ} (hz : Qf z) {c : ℝ}
    (hMs : M.space = K.space ∩ {x | z x ≤ c})
    {a s : Finset E} (ha : a ∈ M.faces) (hs : s ∈ K.faces)
    (hsM : s ∉ M.faces) (has : a ⊆ s) :
    convexHull ℝ (a : Set E) ⊆ {x | x ∈ K.space ∧ z x = c} := by
  intro x hx
  have hxM := M.convexHull_subset_space ha hx
  have hxc := (hMs.subset hxM).2
  refine ⟨(hMs.subset hxM).1, le_antisymm hxc ?_⟩
  by_contra hn
  have hlt : z x < c := lt_of_not_ge hn
  obtain ⟨y, hys, hy⟩ := (convex_convexHull ℝ (s : Set E)).cwx
    (isOpen_lt hz continuous_const) ⟨x, convexHull_mono has hx, hlt⟩
  exact hsM (K.bNj M hMK hs hys
    (hMs.symm.subset ⟨K.convexHull_subset_space hs (intrinsicInterior_subset hys),
      (show z y ≤ c from le_of_lt hy)⟩))
end PoincareMT.aY
end
section
open Set Geometry Filter Topology
open scoped Topology
namespace PoincareMT.aY
open Classical in
theorem acqW
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hG : G.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : Set X) (Q : Set E) (hGs : G.space = {z | z ∈ K.space ∧ g z ∈ S})
    (fq : ∀ x ∈ G.space ∩ Q,
      Nonempty (aes e S (g '' K.space) (g x) true))
    (hinterior : ∀ x ∈ G.space \ Q,
      Nonempty (aes e S (g '' K.space) (g x) false)) :
    (∀ a ∈ G.faces, a.card ≤ 2) ∧
    (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard =
      if (v : E) ∈ Q then 1 else 2) ∧
    G.space ∩ Q = Subtype.val '' {v : G.vertices |
      (G.lJ.pZ.neighborSet v).ncard = 1} := by
  apply G.rz1 hG Q
  intro x hx
  have hxK := (hGs.subset hx).1
  by_cases hxQ : x ∈ Q
  · obtain ⟨C⟩ := fq x ⟨hx, hxQ⟩
    obtain ⟨d, rim, hd, hxr, _, iJ⟩ := rz0
      K hK hg hgi C.chart C.compatible C.coordinates C.bwO
      (by simpa using C.bnu) (by simpa using C.bpz)
      ⟨x, hxK⟩ C.a3y C.bnt C.center_zero
    obtain ⟨u, hu, acP⟩ := hd.gSE hxr
    refine ⟨u, u, hu, hu, fun _ => rfl, fun hn => (hn hxQ).elim, ?_⟩
    filter_upwards [iJ, acP] with z hz hz'
    simpa only [union_self, hGs, mem_ofPred_eq] using hz.trans hz'
  · obtain ⟨C⟩ := hinterior x ⟨hx, hxQ⟩
    obtain ⟨d, rim, hd, hxd, _, iJ⟩ := acrj
      K hK hg hgi C.chart C.compatible C.coordinates C.bwO
      (by simpa using C.bnu) (by simpa using C.bpz)
      ⟨x, hxK⟩ C.a3y C.bnt C.center_zero
    obtain ⟨u, v, hu, hv, hinter, acP⟩ := hd.kfp hxd
    refine ⟨u, v, hu, hv, fun h => (hxQ h).elim, fun _ => hinter, ?_⟩
    filter_upwards [iJ, acP] with z hz hz'
    simpa only [hGs, mem_ofPred_eq] using hz.trans hz'
end PoincareMT.aY
end
section
open Set Geometry Module
namespace Geometry
theorem e5.ne8
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X]
    (hdim : finrank ℝ E = 2)
    {e : ι → Qb X (Fin 3 → ℝ)}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (Q : Qb X (Fin 3 → ℝ))
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz (Fin 3 → ℝ))
    (J : SimplicialComplex ℝ (Fin 3 → ℝ)) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ P : SimplicialComplex ℝ (Fin 3 → ℝ), P.faces.Finite ∧
      P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      P.space ⊆ J.space ∧ (∀ a ∈ P.faces, a.card ≤ 3) ∧
      ∀ x ∈ J.space, Q.symm x ∈ f '' K.space ↔ x ∈ P.space := by
  have hcard (a : Finset E) (ha : a ∈ K.faces) : a.card ≤ 2 + 1 := by
    simpa only [Fintype.card_coe, hdim] using
      (K.indep ha).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨P, hP, hPs, hPc⟩ :=
    hf.qOg K hK hcard Q hQ J hJ hJQ
  refine ⟨P, hP, hPs, fun x hx => (hPs.subset hx).2, hPc, ?_⟩
  intro x hx
  constructor
  · intro hxS
    exact hPs.symm.subset
      ⟨⟨Q.symm x, ⟨hxS, Q.map_target (hJQ hx)⟩, Q.right_inv (hJQ hx)⟩, hx⟩
  · intro hxP
    obtain ⟨⟨y, ⟨hyS, hyQ⟩, rfl⟩, _⟩ := hPs.subset hxP
    simpa only [Q.left_inv hyQ] using hyS
theorem e5.acrX
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qe X] [T2Space X]
    {e : ι → Qb X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hinj : InjOn f K.space)
    (Q : Qb X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J P : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space) :
    ∃ g : F → E, fF g P.space ∧
      MapsTo g P.space K.space ∧ InjOn g P.space ∧
      (∀ w ∈ P.space, f (g w) = Q.symm w) ∧
      (∀ x ∈ K.space, f x ∈ Q.source → Q (f x) ∈ J.space → g (Q (f x)) = x) ∧
      g '' P.space = {x | x ∈ K.space ∧ f x ∈ Q.source ∧ Q (f x) ∈ J.space} := by
  obtain ⟨L, g, _, hLs, hg, hgK, hright, hleft⟩ :=
    hf.egd K hK hinj Q hQ J hJ hJQ
  have hLP : L.space = P.space := hLs.trans hPs.symm
  have hgP := hg.restrict P hP hLP.symm.subset
  have jU (w : F) (hw : w ∈ P.space) :
      f (g w) ∈ Q.source ∧ Q (f (g w)) = w := hright w (hLP.symm.subset hw)
  have u7 (w : F) (hw : w ∈ P.space) : f (g w) = Q.symm w := by
    exact (Q.left_inv (jU w hw).1).symm.trans
      (congrArg Q.symm (jU w hw).2)
  have hginj : InjOn g P.space := by
    intro a ha b hb hab
    exact ((jU a ha).2.symm.trans (congrArg (fun x => Q (f x)) hab)).trans
      (jU b hb).2
  refine ⟨g, hgP, fun w hw => hgK (hLP.symm.subset hw), hginj, u7, hleft, ?_⟩
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hgK (hLP.symm.subset hw), (jU w hw).1,
      (jU w hw).2.symm ▸ (hPs.subset hw).2⟩
  · rintro ⟨hx, hsource, ko⟩
    exact ⟨Q (f x), hPs.symm.subset ⟨⟨f x, ⟨mem_image_of_mem f hx, hsource⟩, rfl⟩,
      ko⟩, hleft x hx hsource ko⟩
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY.adW
local notation "V3" => (Fin 3 → ℝ)
local notation "C" => closedBall (0 : V3) 1
local notation "Q" => sphere (0 : V3) 1
variable {X ι : Type*} [Qe X]
  {e : ι → Qb X V3} {D S : Set X}
theorem image_closedBall (b : adW e D S) : b.map '' C = D := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [b.map_eq ⟨z, hz⟩]
    exact (b.parametrization ⟨z, hz⟩).property
  · intro hx
    refine ⟨b.parametrization.symm ⟨x, hx⟩,
      (b.parametrization.symm ⟨x, hx⟩).property, ?_⟩
    rw [b.map_eq, b.parametrization.apply_symm_apply]
theorem isEmbedding (b : adW e D S) :
    Topology.IsEmbedding (fun z : C => b.map z) := by
  have hfun : (fun z : C => b.map z) = (fun z : C => (b.parametrization z : X)) :=
    funext b.map_eq
  rw [hfun]
  exact Topology.IsEmbedding.subtypeVal.comp b.parametrization.isEmbedding
theorem isCompact (b : adW e D S) : Qg D := by
  rw [← b.image_closedBall]
  exact (isCompact_closedBall (0 : V3) 1).image_of_continuousOn b.afd.continuousOn
theorem image_sphere (b : adW e D S) : b.map '' Q = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [b.map_eq ⟨z, sphere_subset_closedBall hz⟩]
    exact (b.aBy ⟨z, sphere_subset_closedBall hz⟩).mpr hz
  · intro hx
    let z : C := b.parametrization.symm ⟨x, b.aoY hx⟩
    have hval : (b.parametrization z : X) = x :=
      congrArg Subtype.val (b.parametrization.apply_symm_apply ⟨x, b.aoY hx⟩)
    have hzQ : (z : V3) ∈ Q := (b.aBy z).mp (by rw [hval]; exact hx)
    exact ⟨z, hzQ, (b.map_eq z).trans hval⟩
theorem mem_interior_iff (b : adW e D S) (x : C) :
    (b.parametrization x : X) ∈ interior D ↔ (x : V3) ∈ ball 0 1 := by
  have h := b.afd.f6y rfl b.isEmbedding x
  rwa [b.image_closedBall, b.map_eq x, interior_closedBall _ one_ne_zero] at h
theorem image_ball (b : adW e D S) : b.map '' ball (0 : V3) 1 = interior D := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [b.map_eq ⟨z, ball_subset_closedBall hz⟩]
    exact (b.mem_interior_iff ⟨z, ball_subset_closedBall hz⟩).mpr hz
  · intro hx
    let z : C := b.parametrization.symm ⟨x, interior_subset hx⟩
    have hval : (b.parametrization z : X) = x :=
      congrArg Subtype.val (b.parametrization.apply_symm_apply ⟨x, interior_subset hx⟩)
    have hz : (z : V3) ∈ ball 0 1 := (b.mem_interior_iff z).mp (by rw [hval]; exact hx)
    exact ⟨z, hz, (b.map_eq z).trans hval⟩
theorem dH8 (b : adW e D S) : interior D = D \ S := by
  have hinj : InjOn b.map C := by
    intro x hx y hy hxy
    have h : (⟨x, hx⟩ : C) = ⟨y, hy⟩ := b.isEmbedding.injective hxy
    exact congrArg Subtype.val h
  rw [← b.image_ball, ← closedBall_sdiff_sphere,
    hinj.image_sdiff_subset sphere_subset_closedBall, b.image_closedBall, b.image_sphere]
theorem frontier_eq [T2Space X] (b : adW e D S) : frontier D = S := by
  rw [frontier, b.isCompact.isClosed.closure_eq, b.dH8]
  ext x
  change (x ∈ D ∧ ¬ (x ∈ D ∧ x ∉ S)) ↔ x ∈ S
  constructor
  · intro hx
    by_contra hnot
    exact hx.2 ⟨hx.1, hnot⟩
  · exact fun hx => ⟨b.aoY hx, fun h => h.2 hx⟩
theorem aJn [T2Space X] (b : adW e D S) :
    closure (interior D) = D := by
  rw [← b.image_ball]
  apply Subset.antisymm
  · apply closure_minimal _ b.isCompact.isClosed
    exact (image_mono ball_subset_closedBall).trans b.image_closedBall.subset
  · have hc : Qh b.map (closure (ball (0 : V3) 1)) := by
      rw [closure_ball _ one_ne_zero]
      exact b.afd.continuousOn
    have h := hc.image_closure
    rwa [closure_ball _ one_ne_zero, b.image_closedBall] at h
theorem cDZ (b : adW e D S) : IsConnected (interior D) := by
  rw [← b.image_ball]
  exact (isConnected_ball (x := (0 : V3)) zero_lt_one).image b.map
    (b.afd.continuousOn.mono ball_subset_closedBall)
theorem subset_interior (b : adW e D S) {R : Set X}
    (hDR : D ⊆ R) (hS : S ⊆ interior R) : D ⊆ interior R := by
  intro x hx
  by_cases hxS : x ∈ S
  · exact hS hxS
  · apply interior_mono hDR
    rw [b.dH8]
    exact ⟨hx, hxS⟩
end PoincareMT.aY.adW
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem kmq
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) (s : Finset E)
    (k9 : ∀ t ∈ K.faces, s ⊆ t → t ∈ L.faces) :
    L.m6 s = K.m6 s := by
  classical
  apply le_antisymm (K.bG0 L hLK s)
  intro a ha
  obtain ⟨b, hb, q7, hchain, heq⟩ :=
    (K.bD8 a).mp ha.1
  have hbf (v : Finset E) (hv : v ∈ b) : v ∈ L.faces := by
    have hcv : v.centroid ℝ id ∈ a :=
      heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hsu, aWL⟩ := ha.2 _ hcv
    have hueq : (⟨u, hu⟩ : K.faces) = ⟨v, q7 v hv⟩ :=
      K.aGt aWL
    have huv : u = v := congrArg Subtype.val hueq
    exact k9 v (q7 v hv) (huv ▸ hsu)
  refine ⟨(L.bD8 a).mpr
    ⟨b, hb, hbf, hchain, heq⟩, ?_⟩
  intro x hx
  obtain ⟨u, hu, hsu, hux⟩ := ha.2 x hx
  exact ⟨u, k9 u hu hsu, hsu, hux⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.ash
open dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem acFu {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) :
    ∃ b : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ q, b.f8 := by
  obtain ⟨e, he, heb⟩ := hd.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let C := closedBall (0 : Fin 2 → ℝ) 1
  have hmem (x : C) : (x : Fin 2 → ℝ) ∈ sphere (0 : Fin 2 → ℝ) 1 ↔
      (e.symm x : E) ∈ q := by
    have h := heb (e.symm x)
    rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
    exact h.symm
  let b := e.symm.aqz sphere_subset_closedBall hd.1 hmem
  have htri := he.symm
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := htri
  have cW : (J.aVZ C).space = sphere (0 : Fin 2 → ℝ) 1 := by
    rw [J.a8j (isCompact_closedBall _ _).isClosed
      (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall
        (mem_ball_self zero_lt_one)⟩ hJs, frontier_closedBall _ one_ne_zero]
  exact ⟨b, he.symm.aqz sphere_subset_closedBall hd.1 hmem
    (J.aVZ C) (J.a8i C hJ) cW⟩
theorem acDJ {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) :
    ∃ H : d ≃ₜ aU5 true q, H.f8 ∧
      (∀ x : q, (H ⟨x, hd.1 x.property⟩ : E × ℝ) = ((x : E), 0)) ∧
      (∀ x : d, (x : E) ∈ q ↔ (H x : E × ℝ) ∈ q ×ˢ {(0 : ℝ)}) := by
  obtain ⟨b, hb⟩ := acFu hd
  have hcap := (f9F true b hb).blH
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have eiV := hb.symm
  obtain ⟨_, ⟨Q, hQ, hQq, _⟩, _⟩ := eiV
  let I : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hI : fF I q := ⟨Q, hQ, hQq, Q.wY I⟩
  obtain ⟨e, he, heval⟩ := hI.akI
    (fun x _ y _ h ↦ congrArg Prod.fst h)
  have him : I '' q = q ×ˢ {(0 : ℝ)} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨z.1, hz, Prod.ext rfl hz0.symm⟩
  let eb := e.trans (Homeomorph.setCongr him)
  have heb : eb.f8 := he.setCongr rfl him
  obtain ⟨H, hH, hHb, bfl⟩ := hd.exists_extension hcap eb heb
  refine ⟨H, hH, ?_, bfl⟩
  intro x
  exact (congrArg Subtype.val (hHb x)).trans (heval x)
end PoincareMT.aY.ash
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
theorem acex
    {E X : Type*} [Qe X]
    (A : Set E) {R : Set X} {eps : ℝ} (c : E × ℝ → X)
    (hclosed : IsClosed (c '' (A ×ˢ Icc (0 : ℝ) eps)))
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Ico (0 : ℝ) eps)))) :
    frontier ((Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Icc (0 : ℝ) eps))) ⊆
      (Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ {eps})) := by
  intro x hx
  have hxD : (x : X) ∈ c '' (A ×ˢ Icc (0 : ℝ) eps) :=
    (hclosed.preimage continuous_subtype_val).closure_subset (frontier_subset_closure hx)
  obtain ⟨z, hz, hzx⟩ := hxD
  have heq : z.2 = eps := by
    apply le_antisymm hz.2.2
    by_contra hn
    have xQ : x ∈ (Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Ico (0 : ℝ) eps)) :=
      ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hn⟩, hzx⟩
    have hsub : (Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Ico (0 : ℝ) eps)) ⊆
        (Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Icc (0 : ℝ) eps)) := by
      rintro y ⟨w, hw, hwy⟩
      exact ⟨w, ⟨hw.1, hw.2.1, hw.2.2.le⟩, hwy⟩
    have hi : x ∈ interior ((Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Icc (0 : ℝ) eps))) :=
      interior_mono hsub (by rwa [hopen.interior_eq])
    exact hx.2 hi
  exact ⟨z, ⟨hz.1, heq⟩, hzx⟩
def acey {X : Type*} [Qe X]
    {D R : Set X} (hDR : D ⊆ R) : D ≃ₜ ((Subtype.val : R → X) ⁻¹' D) where
  toFun x := ⟨⟨x, hDR x.property⟩, x.property⟩
  invFun x := ⟨(x : R), x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
theorem acez
    {E X : Type*} [Qe E] [Qe X]
    (A : Set E) {R : Set X} {eps : ℝ} (oQ : 0 < eps) (c : E × ℝ → X)
    (hclosed : IsClosed (c '' (A ×ˢ Icc (0 : ℝ) eps)))
    (hDR : c '' (A ×ˢ Icc (0 : ℝ) eps) ⊆ R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (A ×ˢ Ico (0 : ℝ) eps))))
    (C : (A ×ˢ Icc (0 : ℝ) eps) ≃ₜ (c '' (A ×ˢ Icc (0 : ℝ) eps)))
    (hCv : ∀ z, (C z : X) = c z)
    (Q : I → (c '' (A ×ˢ Icc (0 : ℝ) eps)) ≃ₜ (c '' (A ×ˢ Icc (0 : ℝ) eps)))
    (hQ : Qf (fun z : I × (c '' (A ×ˢ Icc (0 : ℝ) eps)) => Q z.1 z.2))
    (hQi : Qf (fun z : I × (c '' (A ×ˢ Icc (0 : ℝ) eps)) => (Q z.1).symm z.2))
    (hQzero : Q 0 = Homeomorph.refl _)
    (hinner : ∀ t : I, ∀ x : A,
      Q t (C ⟨(x, eps), x.property, oQ.le, le_rfl⟩) =
        C ⟨(x, eps), x.property, oQ.le, le_rfl⟩) :
    ∃ G : I → R ≃ₜ R,
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, ∀ x : (c '' (A ×ˢ Icc (0 : ℝ) eps)),
        G t ⟨x, hDR x.property⟩ = ⟨Q t x, hDR (Q t x).property⟩) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ c '' (A ×ˢ Icc (0 : ℝ) eps) → G t x = x) := by
  let D := c '' (A ×ˢ Icc (0 : ℝ) eps)
  let T : Set R := (Subtype.val : R → X) ⁻¹' D
  let J : D ≃ₜ T := acey hDR
  let F (t : I) : T ≃ₜ T := J.symm.trans ((Q t).trans J)
  have hT : IsClosed T := hclosed.preimage continuous_subtype_val
  have hfix (t : I) (x : T) (hx : (x : R) ∈ frontier T) : F t x = x := by
    obtain ⟨z, hz, hzx⟩ := acex A c hclosed hopen hx
    have nbA : z.2 = eps := hz.2
    let a : A := ⟨z.1, hz.1⟩
    let y : (A ×ˢ Icc (0 : ℝ) eps) := ⟨(a, eps), a.property, oQ.le, le_rfl⟩
    have hy : C y = J.symm x := by
      apply Subtype.ext
      rw [hCv]
      change c ((z.1), eps) = (x : R)
      simpa only [← nbA, Prod.eta] using hzx
    have hfx : Q t (J.symm x) = J.symm x := by
      rw [← hy]
      exact hinner t a
    change J (Q t (J.symm x)) = x
    rw [hfx, J.apply_symm_apply]
  let G (t : I) := (F t).aY7 hT (hfix t)
  have hFc : Qf (fun z : I × T => F z.1 z.2) := by
    exact J.continuous.comp (f := fun z : I × T => Q z.1 (J.symm z.2))
      (hQ.comp (f := fun z : I × T => (z.1, J.symm z.2))
        (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd)))
  have ncC : Qf (fun z : I × T => (F z.1).symm z.2) := by
    exact J.continuous.comp (f := fun z : I × T => (Q z.1).symm (J.symm z.2))
      (hQi.comp (f := fun z : I × T => (z.1, J.symm z.2))
        (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd)))
  have aWl (t : I) (x : D) :
      G t ⟨x, hDR x.property⟩ = ⟨Q t x, hDR (Q t x).property⟩ := by
    rw [Homeomorph.bBo _ hT _ x.property]
    rfl
  have anQ (t : I) (x : R) (hx : (x : X) ∉ D) : G t x = x :=
    Homeomorph.b7E _ hT _ hx
  refine ⟨G, Homeomorph.gYF F hT hFc hfix,
    Homeomorph.kqN F hT ncC hfix, ?_, aWl, anQ⟩
  apply Homeomorph.ext
  intro x
  by_cases hx : (x : X) ∈ D
  · have h := aWl 0 ⟨x, hx⟩
    rw [hQzero] at h
    exact h
  · exact anQ 0 x hx
theorem acdZ
    {E V X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa V] [Qc ℝ V]
    [Qe X] [T2Space X]
    (e : ι → Qb X V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} {eps : ℝ} (oQ : 0 < eps)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) eps))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) eps) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) eps) R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) eps))))
    (H : I → K.space ≃ₜ K.space)
    (hc : Qf (fun z : I × K.space => H z.1 z.2))
    (hci : Qf (fun z : I × K.space => (H z.1).symm z.2))
    (hzero : ∀ x, H 0 x = x)
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ K.space))
    (hvalue : ∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (H t x : E)) :
    ∃ G : I → R ≃ₜ R,
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
        (G t ⟨c z, hmap z.property⟩ : X) = c (cM4 oQ H hc hci t z)) ∧
      (∀ t : I, ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
        ((G t).symm ⟨c z, hmap z.property⟩ : X) =
          c ((cM4 oQ H hc hci t).symm z)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G t x = x) ∧
      (∀ t : I, ∀ x : K.space,
        (G t ⟨c (x, 0), hmap ⟨x.property, le_rfl, oQ.le⟩⟩ : X) = c (H t x, 0)) ∧
      (∀ t : I, ∀ x : K.space,
        G t ⟨c (x, eps), hmap ⟨x.property, oQ.le, le_rfl⟩⟩ =
          ⟨c (x, eps), hmap ⟨x.property, oQ.le, le_rfl⟩⟩) := by
  obtain ⟨C, Q, hCv, _, hD, hQ, hQi, hQzero, hconj, o9, hinner, _⟩ :=
    acew e K hK oQ c apZ hemb H hc hci hzero track bnK hvalue
  have hDR : c '' (K.space ×ˢ Icc (0 : ℝ) eps) ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmap hz
  obtain ⟨G, hG, hGi, aoQ, aWl, anQ⟩ := acez
    K.space oQ c hD hDR hopen C hCv Q hQ hQi hQzero hinner
  have hval (t : I) (z : (K.space ×ˢ Icc (0 : ℝ) eps)) :
      (G t ⟨c z, hmap z.property⟩ : X) = c (cM4 oQ H hc hci t z) := by
    have h := congrArg Subtype.val (aWl t (C z))
    have hin : (⟨C z, hDR (C z).property⟩ : R) = ⟨c z, hmap z.property⟩ :=
      Subtype.ext (hCv z)
    rw [hin] at h
    exact h.trans ((congrArg Subtype.val (hconj t z)).trans (hCv _))
  refine ⟨G, hG, hGi, aoQ, hval, ?_, anQ, ?_, ?_⟩
  · intro t z
    have h := hval t ((cM4 oQ H hc hci t).symm z)
    rw [(cM4 oQ H hc hci t).apply_symm_apply] at h
    have heq : G t ⟨c ((cM4 oQ H hc hci t).symm z),
        hmap ((cM4 oQ H hc hci t).symm z).property⟩ =
        ⟨c z, hmap z.property⟩ := Subtype.ext h
    exact congrArg Subtype.val ((G t).symm_apply_eq.mpr heq.symm)
  · intro t x
    rw [hval t ⟨(x, 0), x.property, le_rfl, oQ.le⟩,
      rvk]
  · intro t x
    apply Subtype.ext
    rw [hval t ⟨(x, eps), x.property, oQ.le, le_rfl⟩,
      rvm oQ H hc hci hzero]
end PoincareMT.aY.br8
end
section
open Set Geometry Topology unitInterval
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {D : Set E}
theorem kqM
    (hD : IsClosed D) (H : I → D ≃ₜ D)
    (hfix : ∀ t (x : D), (x : E) ∈ frontier D → H t x = x)
    (hc : Qf (fun z : I × D => H z.1 z.2))
    (f : (ℝ × E) → E) (hf : fF f (Icc (0 : ℝ) 1 ×ˢ D))
    (hfv : ∀ t : I, ∀ x : D, f ((t : ℝ), x) = (H t x : E)) :
    ∃ g : (ℝ × E) → E,
      (∀ t : I, ∀ x : E, g ((t : ℝ), x) = (H t).aY7 hD (hfix t) x) ∧
      ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF g (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  let G (t : I) := (H t).aY7 hD (hfix t)
  let g (z : ℝ × E) := G (projIcc 0 1 zero_le_one z.1) z.2
  have hgv (t : I) (x : E) : g ((t : ℝ), x) = G t x := by
    simp only [g, projIcc_val]
  have hG : Qf (fun z : I × E => G z.1 z.2) :=
    gYF H hD hc hfix
  have ht : Qf (fun z : ℝ × E => projIcc (0 : ℝ) 1 zero_le_one z.1) :=
    continuous_projIcc.comp continuous_fst
  have hp : Qf (fun z : ℝ × E => (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)) :=
    ht.prodMk continuous_snd
  have hgc : Qf g := by
    change Continuous ((fun z : I × E => G z.1 z.2) ∘
      (fun z : ℝ × E => (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)))
    exact hG.comp hp
  refine ⟨g, hgv, ?_⟩
  intro K hK
  apply PoincareMT.aY.br8.ncp K hK hD hf
    hgc.continuousOn
  · intro t ht x hx
    rw [hgv ⟨t, ht⟩ x, hfv ⟨t, ht⟩ ⟨x, hx.2⟩]
    exact (H ⟨t, ht⟩).bBo hD (hfix ⟨t, ht⟩) hx.2
  · intro t ht x hx
    rw [hgv ⟨t, ht⟩ x]
    exact (H ⟨t, ht⟩).b7E hD (hfix ⟨t, ht⟩) hx.2
end Homeomorph
namespace Set
theorem c8.ruS
    {V E : Type*}
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : c8 V D (frontier D))
    (e : D ≃ₜ D) (he : e.f8)
    (hfix : ∀ x : D, (x : E) ∈ frontier D → e x = x) :
    ∃ (H : I → E ≃ₜ E) (F Fi : (ℝ × E) → E),
      H 0 = Homeomorph.refl E ∧ H 1 = e.aY7 hD.isCompact.isClosed hfix ∧
      Qf (fun z : I × E => H z.1 z.2) ∧
      Qf (fun z : I × E => (H z.1).symm z.2) ∧
      (∀ t : I, ∀ x : E, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x : E, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : E, Fi ((t : ℝ), x) = (H t).symm x) ∧
      ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  obtain ⟨J, f, fi, hzero, hone, nT, hc, hci, hf, hfi, hfv, nco⟩ :=
    hD.acdf e he hfix
  let hclosed := hD.isCompact.isClosed
  let H (t : I) := (J t).aY7 hclosed (nT t)
  have acdi (t : I) (x : D) (hx : (x : E) ∈ frontier D) : (J t).symm x = x := by
    apply (J t).injective
    rw [(J t).apply_symm_apply, nT t x hx]
  obtain ⟨F, hFv, hF⟩ := Homeomorph.kqM
    hclosed J nT hc f hf hfv
  obtain ⟨Fi, b3O, hFi⟩ := Homeomorph.kqM
    hclosed (fun t => (J t).symm) acdi hci fi hfi nco
  have acdj (t : I) (x : E) : Fi ((t : ℝ), x) = (H t).symm x := b3O t x
  refine ⟨H, F, Fi, ?_, ?_,
    Homeomorph.gYF J hclosed hc nT,
    Homeomorph.kqN J hclosed hci nT,
    ?_, hFv, acdj, fun K hK => ⟨hF K hK, hFi K hK⟩⟩
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ D
    · change (J 0).aY7 hclosed (nT 0) x = x
      rw [(J 0).bBo hclosed (nT 0) hx, hzero]
      rfl
    · exact (J 0).b7E hclosed (nT 0) hx
  · apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ D
    · rw [e.bBo hclosed hfix hx]
      change (J 1).aY7 hclosed (nT 1) x = (e ⟨x, hx⟩ : E)
      rw [(J 1).bBo hclosed (nT 1) hx, hone]
    · exact ((J 1).b7E hclosed (nT 1) hx).trans
        (e.b7E hclosed hfix hx).symm
  · intro t x hx
    by_cases hxD : x ∈ D
    · exact (J t).ga1 hclosed (nT t)
        ⟨subset_closure hxD, hx⟩
    · exact (J t).b7E hclosed (nT t) hxD
end Set
end
section
open Set Geometry
open scoped Manifold ContDiff
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abSX (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    {P : E → aLx E} {U : Set E}
    (hP : aLx.a9G P U)
    (hU : IsOpen U) (hKU : K.space ⊆ U)
    (hdim : ∀ y ∈ U, Module.finrank ℝ (P y).subspace + 3 = Module.finrank ℝ E)
    (adx : ∀ s ∈ K.faces, ∀ y ∈ convexHull ℝ (s : Set E),
      (P y).subspace.aHD (K.ags s).space) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space,
      letI := atlas; IsManifold (𝓡 3) ∞ K.space := by
  have abp (a : K.space) :
      ∃ e : OpenPartialHomeomorph K.space (EuclideanSpace ℝ (Fin 3)),
      ∃ b : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] E,
      ∃ Q : E → E →L[ℝ] EuclideanSpace ℝ (Fin 3),
        a ∈ e.source ∧
        (∀ z ∈ e.target, ContDiffAt ℝ ∞ Q (b z)) ∧
        ∀ y ∈ e.source, Function.RightInverse b.contLinear (Q y) ∧
          (Q y).ker = (P y).subspace ∧ Q (b (e y)) = Q y ∧
          b (e y) - y ∈ (P y).subspace := by
    obtain ⟨s, hs, has⟩ := K.aYl hfinite a.property
    apply K.abSY hfinite (by simpa using hpure) hs
      (fun t ht _ hcard => ?_) a has hP hU (hKU a.property)
      (by simpa using hdim) (adx s hs a (intrinsicInterior_subset has))
    apply K.abSZ hcard
    exact b3D t ht (by simpa using hcard)
  choose c b Q hc hQ hspec using abp
  exact abS0 c (fun a => ⟨a, hc a⟩)
    Subtype.val (fun y => (P y).subspace) b Q hQ hspec
theorem abS1 (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (alO : ∀ t ∈ K.faces, t.card = 2 → IsConnected (K.aaQ t).space)
    (b3D : ∀ t ∈ K.faces, t.card = 3 → (K.aaQ t).vertices.ncard = 2)
    (gcB : ∀ p : E, {p} ∈ K.faces →
      ∃ f : E → EuclideanSpace ℝ (Fin 3),
        (K.ags {p}).n9 f ∧
        InjOn f (K.ags {p}).space ∧
        (interior (f '' (K.ags {p}).space)).Nonempty) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space,
      letI := atlas; IsManifold (𝓡 3) ∞ K.space := by
  obtain ⟨U, hU, hKU, P, hP, hdim, adx⟩ :=
    abSV K hK hfinite hpure alO b3D gcB
  exact abSX K hfinite hpure b3D hP hU hKU hdim adx
end PoincareMT.aY.Smoothing
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem ciR (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qg s) (hcv : Convex ℝ s)
    (oD : K.space = s) (A : E →ᵃ[ℝ] ℝ)
    (hneg : ∃ q ∈ interior s, A q < 0)
    (adH : ∃ w ∈ interior s, A w = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    c8 F (frontier s ∩ {x | 0 ≤ A x}) (frontier s ∩ {x | A x = 0}) := by
  obtain ⟨q, hq, hAq⟩ := hneg
  obtain ⟨w, hw, hAw⟩ := adH
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-q)
  let C := a '' s
  let L : E →ₗ[ℝ] ℝ := (-A q)⁻¹ • A.linear
  have hpos : 0 < -A q := neg_pos.mpr hAq
  have heval (x : E) : L (a x) = (A x - A q) / (-A q) := by
    change (-A q)⁻¹ * A.linear (-q + x) = _
    have hsub : A.linear (x - q) = A x - A q := A.linearMap_vsub x q
    rw [show -q + x = x - q by abel, hsub]
    exact (div_eq_inv_mul _ _).symm
  have hcap (x : E) : 1 ≤ L (a x) ↔ 0 ≤ A x := by
    rw [heval, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  have lW (x : E) : L (a x) = 1 ↔ A x = 0 := by
    rw [heval, div_eq_iff hpos.ne']
    constructor <;> intro h <;> linarith
  have hLw : L (a w) = 1 := (lW w).mpr hAw
  have hL : L ≠ 0 := by
    intro he
    simp only [he, LinearMap.zero_apply] at hLw
    exact zero_ne_one hLw
  have hC : Qg C := hs.image a.continuous
  have a3t : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have aRV (x : E) (hx : x ∈ interior s) : a x ∈ interior C := by
    change a x ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact mem_image_of_mem a hx
  have haq : a q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hC0 : (0 : E) ∈ interior C := haq ▸ aRV q hq
  have hfa : a '' frontier s = frontier C := a.toHomeomorph.image_frontier s
  have cW (x : E) : a x ∈ frontier C ↔ x ∈ frontier s := by
    rw [← hfa]
    exact a.injective.mem_set_image
  have aWW : K.n9 a := K.wY a.toContinuousAffineMap
  let J := aWW.afc a.injective.injOn
  have hJ : J.faces.Finite := aWW.apx _ hK
  have hJC : J.space = C := by rw [aWW.akX, oD]
  have hp := J.abQT hJ hC a3t hC0 hJC L hL
    ⟨a w, aRV w hw, hLw⟩ hdim
  have abRd : a.symm '' (frontier C ∩ {x | 1 ≤ L x}) =
      frontier s ∩ {x | 0 ≤ A x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(cW (a.symm y)).mp (by simpa using hy.1),
        (hcap (a.symm y)).mp (by simpa using hy.2)⟩
    · intro hx
      exact ⟨a x, ⟨(cW x).mpr hx.1, (hcap x).mpr hx.2⟩, a.symm_apply_apply x⟩
  have abRe : a.symm '' (frontier C ∩ {x | L x = 1}) =
      frontier s ∩ {x | A x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(cW (a.symm y)).mp (by simpa using hy.1),
        (lW (a.symm y)).mp (by simpa using hy.2)⟩
    · intro hx
      exact ⟨a x, ⟨(cW x).mpr hx.1, (lW x).mpr hx.2⟩, a.symm_apply_apply x⟩
  have wL := hp.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change c8 F (a.symm '' (frontier C ∩ {x | 1 ≤ L x}))
    (a.symm '' (frontier C ∩ {x | L x = 1})) at wL
  rwa [abRd, abRe] at wL
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => (Ico (0 : ℝ) (1 / 8))
local notation "B" => (closedBall (0 : V3) 1)
local notation "S0" => (sphere (0 : V3) 1)
variable {X : Type*} [Qe X] {D S : Set X}
theorem abHY
    (hD : aPk V3 D S) (s : S0 ≃ₜ S) :
    ∃ (phi : B ≃ₜ D) (U : Set D) (g : (S × I) ≃ₜ U),
      (∀ x : S0, phi ⟨x, sphere_subset_closedBall x.property⟩ =
        ⟨s x, hD.1 (s x).property⟩) ∧
      (∀ x : B, (x : V3) ∈ S0 ↔ (phi x : X) ∈ S) ∧
      U = {x | (7 / 8 : ℝ) < ‖(phi.symm x : V3)‖} ∧ IsOpen U ∧
      (∀ p : S × I, (phi.symm (g p : D) : V3) =
        cjm ((s.symm p.1 : V3), (p.2 : ℝ))) ∧
      (∀ p : S × I, ‖(phi.symm (g p : D) : V3)‖ = 1 - (p.2 : ℝ)) ∧
      (∀ p : S × I, (p.2 : ℝ) = 0 → ((g p : D) : X) = (p.1 : X)) ∧
      ∀ p : S × I, ((g p : D) : X) ∈ S ↔ (p.2 : ℝ) = 0 := by
  have hunit : aPk V3 B S0 :=
    ⟨sphere_subset_closedBall, Homeomorph.refl B, fun _ => Iff.rfl⟩
  obtain ⟨phi, jw, fq⟩ := hunit.exists_extension hD s
  obtain ⟨F, _, aos, bEy, avB⟩ := f6l
  let C : Set (V3 × ℝ) := S0 ×ˢ Icc (0 : ℝ) (1 / 8)
  let T : Set V3 := (norm : V3 → ℝ) ⁻¹' Icc (7 / 8 : ℝ) 1
  let C0 : Set (V3 × ℝ) := S0 ×ˢ I
  let T0 : Set V3 := {x | (7 / 8 : ℝ) < ‖x‖ ∧ ‖x‖ ≤ 1}
  have hC : C0 ⊆ C := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.le⟩
  have hT : T0 ⊆ T := fun _ hx => ⟨hx.1.le, hx.2⟩
  have hFT (p : C) : (p : V3 × ℝ) ∈ C0 ↔ (F p : V3) ∈ T0 := by
    change ((p : V3 × ℝ).1 ∈ S0 ∧
      0 ≤ (p : V3 × ℝ).2 ∧ (p : V3 × ℝ).2 < 1 / 8) ↔
      (7 / 8 : ℝ) < ‖(F p : V3)‖ ∧ ‖(F p : V3)‖ ≤ 1
    rw [bEy]
    constructor
    · intro hp
      constructor <;> linarith [hp.2.1, hp.2.2]
    · intro hp
      exact ⟨p.property.1, p.property.2.1, by linarith [hp.1]⟩
  let F0 : C0 ≃ₜ T0 := F.aqz hC hT hFT
  let U : Set D := {x | (7 / 8 : ℝ) < ‖(phi.symm x : V3)‖}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_norm.comp (continuous_subtype_val.comp phi.symm.continuous))
  let q : T0 ≃ₜ U := {
    toFun := fun x => ⟨phi ⟨x, mem_closedBall_zero_iff.mpr x.property.2⟩, by
      change (7 / 8 : ℝ) < ‖(phi.symm (phi _) : V3)‖
      rw [phi.symm_apply_apply]
      exact x.property.1⟩
    invFun := fun y => ⟨phi.symm y, y.property,
      mem_closedBall_zero_iff.mp (phi.symm y).property⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change (phi.symm (phi _) : V3) = (x : V3)
      rw [phi.symm_apply_apply]
    right_inv := by
      intro y
      apply Subtype.ext
      exact phi.apply_symm_apply (y : D)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let a : (S × I) ≃ₜ C0 :=
    (s.symm.prodCongr (Homeomorph.refl I)).trans (Homeomorph.Set.prod S0 I).symm
  let g := (a.trans F0).trans q
  have ag6 (p : S × I) : (phi.symm (g p : D) : V3) =
      cjm ((s.symm p.1 : V3), (p.2 : ℝ)) := by
    change (phi.symm (phi _) : V3) = _
    rw [phi.symm_apply_apply]
    exact aos ⟨((s.symm p.1 : V3), (p.2 : ℝ)),
      (s.symm p.1).property, p.2.property.1, p.2.property.2.le⟩
  have d7U (p : S × I) : ‖(phi.symm (g p : D) : V3)‖ = 1 - (p.2 : ℝ) := by
    change ‖(phi.symm (phi _) : V3)‖ = _
    rw [phi.symm_apply_apply]
    exact bEy ⟨((s.symm p.1 : V3), (p.2 : ℝ)),
      (s.symm p.1).property, p.2.property.1, p.2.property.2.le⟩
  refine ⟨phi, U, g, jw, fq, rfl, hU, ag6, d7U, ?_, ?_⟩
  · intro p hp
    have jU : (phi.symm (g p : D) : V3) = (s.symm p.1 : V3) := by
      change (phi.symm (phi _) : V3) = _
      rw [phi.symm_apply_apply]
      exact avB ⟨((s.symm p.1 : V3), (p.2 : ℝ)),
        (s.symm p.1).property, p.2.property.1, p.2.property.2.le⟩ hp
    have heq : (g p : D) = phi
        ⟨s.symm p.1, sphere_subset_closedBall (s.symm p.1).property⟩ := by
      apply phi.symm.injective
      rw [phi.symm_apply_apply]
      exact Subtype.ext jU
    rw [heq, jw]
    exact congrArg Subtype.val (s.apply_symm_apply p.1)
  · intro p
    have heq := fq (phi.symm (g p : D))
    rw [phi.apply_symm_apply, mem_sphere_zero_iff_norm, d7U] at heq
    exact heq.symm.trans (sub_eq_self : 1 - (p.2 : ℝ) = 1 ↔ (p.2 : ℝ) = 0)
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.dZW
    (T : aqk R D b) : D ⊆ R := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (T.beI.symm.subset hx)
  obtain ⟨p, hps⟩ := T.disk.nonempty_of_mem_faces hs
  let pD : T.disk.vertices := ⟨p, T.disk.ala hs hps⟩
  have bb5 : s ∈ (T.ambient.jZ p).faces :=
    ⟨T.aQa hs, by simpa only [Finset.insert_eq_of_mem hps] using T.aQa hs⟩
  have hxH := T.bKr pD ((T.ambient.jZ p).convexHull_subset_space bb5 hxs)
  rcases (T.aB3 pD).model with ⟨lU, _⟩ | ⟨wD, aj9⟩
  · exact interior_subset (lU hxH)
  · exact (wD x hxH).mpr ((aj9 x hxH).mp hx).1
variable [FiniteDimensional ℝ E]
theorem aqk.iWx
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ t ∈ T.ambient.faces, ∃ u ∈ T.ambient.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 4 ∧ u.card = 4 ∧ t ≠ u ∧
      (∀ v ∈ T.ambient.faces, s ⊆ v → v.card = 4 → v = t ∨ v = u) ∧
      c8 ℝ (T.ambient.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (T.ambient.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hR : convexHull ℝ (s : Set E) ⊆ R :=
    (T.disk.convexHull_subset_space hs).trans (T.beI.subset.trans T.dZW)
  obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (T.disk.nonempty_of_mem_faces hs)).convexHull
  have aga := T.cWG (hR (intrinsicInterior_subset hxs))
  have hsc : s.card = Module.finrank ℝ E := hscard.trans h3.symm
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu⟩ :=
    T.ambient.iYy T.finite (T.aQa hs) hsc hxs aga
  have d9g : t.card = 4 := by simpa only [h3] using htc
  have b3F : u.card = 4 := by simpa only [h3] using huc
  have k9 : ∀ v ∈ T.ambient.faces, s ⊆ v → v.card = 4 → v = t ∨ v = u := by
    intro v hv hsv hvc
    exact T.ambient.m3T hsc ht hu hv htc huc
      (by simpa only [h3] using hvc) hst hsu hsv htu hxs
  have hbound : ∀ v ∈ T.ambient.faces, v.card ≤ 3 + 1 := by
    intro v hv
    have h := (T.ambient.indep hv).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, h3] using h
  have hpair := T.ambient.dgQ
    hbound (T.aQa hs) ht hu hscard d9g b3F hst hsu htu k9
  refine ⟨t, ht, u, hu, hst, hsu, d9g, b3F, htu, k9, hpair.1, hpair.2, ?_⟩
  exact T.ambient.ef6
    hbound (T.aQa hs) ht hu hscard d9g b3F hst hsu k9
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.abFf
    (T : aqk R D b) (hb : b.f8)
    (p : T.disk.vertices) (c : E ≃ᴬ[ℝ] V) :
    ∃ δ : ℝ, δ ≠ 0 ∧
      ∀ (s u : Finset E) (_hs : s ∈ T.disk.faces), s.card = 3 → (p : E) ∈ s →
        u ∈ T.ambient.faces → u.card = 4 → s ⊆ u →
        ∀ (P : V2 →ᴬ[ℝ] E), Function.Injective P →
          (∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x) →
          ∀ w ∈ convexHull ℝ (u : Set E), ((T.aB3 p).chart w).2 ≠ 0 →
            0 < dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w) *
              (δ * ((T.aB3 p).chart w).2) := by
  classical
  let H := (T.aB3 p).chart
  have a7e : {(p : E)} ∈ T.disk.faces := p.property
  obtain ⟨s0, hs0, hps0, iYv⟩ := T.gW1 a7e
  have hps : (p : E) ∈ s0 := hps0 (Finset.mem_singleton_self _)
  have abGq : s0 ∈ (T.ambient.jZ p).faces :=
    ⟨T.aQa hs0, by simpa only [Finset.insert_eq_of_mem hps] using T.aQa hs0⟩
  have hpH : (p : E) ∈ H.source := T.bKr p
    ((T.ambient.jZ p).subset_space abGq hps)
  have hpD : (p : E) ∈ D := T.beI.subset (T.disk.vertices_subset_space p.property)
  have hpR : (p : E) ∈ R := by
    rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨wD, aj9⟩
    · exact interior_subset (lU hpH)
    · exact (wD p hpH).mpr ((aj9 p hpH).mp hpD).1
  have hdim : Module.finrank ℝ E = 3 := by
    simpa [Module.finrank_prod] using c.toAffineEquiv.linear.finrank_eq
  obtain ⟨u0, hu0, knm, gW2⟩ :=
    T.ambient.iYw T.finite (T.aQa hs0)
      ⟨p, subset_convexHull ℝ _ hps, T.cWG hpR⟩
  have hucard : u0.card = 4 := by simpa [hdim] using gW2
  obtain ⟨P0, fxz, hP0, _, _⟩ := T.rhQ hs0 iYv
  obtain ⟨A, B, hA, _⟩ := T.m3J p c
    hs0 iYv hps hu0 hucard knm P0 fxz hP0
  have abGr : ∃ w ∈ convexHull ℝ (u0 : Set E), (H w).2 ≠ 0 := by
    by_contra! hn
    let a : E →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ V2 ℝ).toAffineMap.comp
      (A.toAffineMap.comp c.toAffineEquiv.toAffineMap)
    have hspan : affineSpan ℝ (u0 : Set E) = ⊤ := by
      simpa using ((T.ambient.indep hu0).bY5 gW2).tot
    have heq : EqOn a (AffineMap.const ℝ E (0 : ℝ)) (u0 : Set E) := by
      intro x hx
      change (A (c x)).2 = 0
      rw [hA x (subset_convexHull ℝ _ hx)]
      exact hn x (subset_convexHull ℝ _ hx)
    have ha : a = AffineMap.const ℝ E (0 : ℝ) := AffineMap.ext_on hspan heq
    have h := congrArg (fun f : E →ᵃ[ℝ] ℝ => f (c.symm (A.symm (0, 1)))) ha
    change (A (c (c.symm (A.symm (0, 1))))).2 = 0 at h
    rw [c.apply_symm_apply, A.apply_symm_apply] at h
    norm_num at h
  obtain ⟨w0, hw0, ju⟩ := abGr
  let n0 := dhI (c.toAffineEquiv.toAffineMap.comp P0.toAffineMap) (c w0)
  have riG : 0 < n0 * n0 := T.abGb hb p c
    hs0 hs0 iYv iYv hps hps hu0 hu0 hucard hucard knm knm
    P0 P0 fxz fxz hP0 hP0 hw0 hw0 (mul_self_pos.mpr ju)
  have hn0 : n0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at riG
    exact lt_irrefl _ riG
  let δ := n0 * (H w0).2
  refine ⟨δ, mul_ne_zero hn0 ju, ?_⟩
  intro s u hs hsc hp hu huc hsu P hPi hP w hw hH
  obtain ⟨α, β, hα, hβ, he⟩ := T.riv hb p c
    hs0 hs iYv hsc hps hp hu0 hu hucard huc knm hsu
    P0 P fxz hPi hP0 hP hw0 hw
  let n := dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w)
  have he' : (n * (δ * (H w).2)) * α = β * (((H w0).2 * (H w).2) ^ 2) := by
    calc
      _ = (n0 * n * α) * ((H w0).2 * (H w).2) := by dsimp [δ]; ring
      _ = (β * ((H w0).2 * (H w).2)) * ((H w0).2 * (H w).2) := by rw [he]
      _ = _ := by ring
  apply (mul_pos_iff_of_pos_right hα).mp
  rw [he']
  exact mul_pos hβ (sq_pos_of_ne_zero (mul_ne_zero ju hH))
end PoincareMT.aY.afP
end
section
open Set Geometry aoI
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.ehc {b d q : Set X}
    (hb : c8 (ℝ × ℝ) b q) (hd : c8 (ℝ × ℝ) d q)
    (hinter : b ∩ d = q) :
    ∃ H : (b ∪ d : Set X) ≃ₜ frontier (aqr 1), H.f8 ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ b ↔ (H x : (ℝ × ℝ) × ℝ) ∈ cap 1) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ d ↔ (H x : (ℝ × ℝ) × ℝ) ∈ disk) := by
  obtain ⟨e, he, heb⟩ := hd.buh gbT
  obtain ⟨H, hH, _, hHb, hHd⟩ := hb.dgR
    (dtJ 1) hinter (e4i one_ne_zero) e he heb
  have cW : cap 1 ∪ disk = frontier (aqr 1) :=
    (fsS (Or.inl rfl)).symm
  let G := (Homeomorph.setCongr (rfl : b ∪ d = b ∪ d)).trans
    (H.trans (Homeomorph.setCongr cW))
  exact ⟨G, hH.setCongr rfl cW, hHb, hHd⟩
theorem c8.gbU {s u b c d q : Set X}
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hu : c8 ((ℝ × ℝ) × ℝ) u (c ∪ d))
    (hb : c8 (ℝ × ℝ) b q) (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d) :
    c8 ((ℝ × ℝ) × ℝ) (s ∪ u) (b ∪ c) := by
  obtain ⟨e, he, heb⟩ := hd.buh gbT
  exact hs.abFd hu hb hc hbd hcd hsu e he heb
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abGs (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hreg : ∀ v ∈ K.vertices, A v ≠ 0)
    (hne : (K.space ∩ {x | A x = 0}).Nonempty) : A.linear ≠ 0 := by
  classical
  intro hA
  obtain ⟨x, hxK, hxA⟩ := hne
  change A x = 0 at hxA
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp hxK
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  apply hreg v hvK
  have h := A.linearMap_vsub v x
  simpa [hA, hxA] using h.symm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abFL
    (hdim : Module.finrank ℝ E = 3) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    {S : Set E} {c : ℝ} {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (bOZ : Function.Injective P)
    (adi : P.boundary ℝ = S ∩ {x | A x = c}) :
    ∃ d : Set E,
      c8 (ℝ × ℝ) d (S ∩ {x | A x = c}) ∧
      d ⊆ {x | A x = c} ∧ d ∩ S = S ∩ {x | A x = c} ∧
      ∀ C : Set E, Convex ℝ C → S ⊆ C → d ⊆ C := by
  let B := A - AffineMap.const ℝ E c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  obtain ⟨a, r, hleft, hright, ha⟩ := B.ccX hB
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  have abFM : P.boundary ℝ ⊆ {x | B x = 0} := by
    intro x hx
    change A x - c = 0
    exact sub_eq_zero.mpr (adi.subset hx).2
  let Q := P.aUZ r.toAffineMap
  have hQ : Function.Injective Q ∧ Q.vH ∧
      a '' Q.boundary ℝ = P.boundary ℝ :=
    P.cLE hP bOZ r.toAffineMap a.toAffineMap
      (fun x hx => hright (abFM hx))
  let d : Set E := a '' closure Q.inside
  have hdP : c8 (ℝ × ℝ) d (P.boundary ℝ) := by
    have h := (Q.aK1 hQ.2.1 hQ.1).affine_image
      a hleft.injective.injOn
    rwa [hQ.2.2] at h
  have ria : d ⊆ {x | B x = 0} := by
    rintro _ ⟨y, _, rfl⟩
    exact ha y
  have aiW : d ⊆ {x | A x = c} := by
    intro x hx
    have h := ria hx
    change A x - c = 0 at h
    exact sub_eq_zero.mp h
  have hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = c}) := by
    rwa [adi] at hdP
  refine ⟨d, hd, aiW, ?_, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      exact ⟨hx.2, aiW hx.1⟩
    · intro x hx
      exact ⟨hd.1 hx, hx.1⟩
  · intro C hC hSC
    exact hdP.iYq P hP bOZ B hB hdim
      ria hC (by
        rintro _ ⟨i, rfl⟩
        exact hSC (adi.subset (P.aWK i)).1)
theorem abFN
    (hdim : Module.finrank ℝ E = 3) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    {S : Set E} {m M : ℝ}
    (bYG : ∀ c ∈ Ioo m M, ∃ (n : ℕ) (P : Polygon E (n + 3)),
      P.vH ∧ Function.Injective P ∧
        P.boundary ℝ = S ∩ {x | A x = c}) :
    ∃ disks : ℝ → Set E, ∀ c ∈ Ioo m M,
      c8 (ℝ × ℝ) (disks c) (S ∩ {x | A x = c}) ∧
      disks c ⊆ {x | A x = c} ∧ disks c ∩ S = S ∩ {x | A x = c} ∧
      ∀ C : Set E, Convex ℝ C → S ⊆ C → disks c ⊆ C := by
  classical
  have oW (c : Ioo m M) : ∃ d : Set E,
      c8 (ℝ × ℝ) d (S ∩ {x | A x = (c : ℝ)}) ∧
      d ⊆ {x | A x = (c : ℝ)} ∧ d ∩ S = S ∩ {x | A x = (c : ℝ)} ∧
      ∀ C : Set E, Convex ℝ C → S ⊆ C → d ⊆ C := by
    obtain ⟨n, P, hP, bOZ, adi⟩ := bYG c c.property
    exact abFL hdim A hA P hP bOZ adi
  choose d hd using oW
  let disks : ℝ → Set E := fun c => if hc : c ∈ Ioo m M then d ⟨c, hc⟩ else ∅
  refine ⟨disks, ?_⟩
  intro c hc
  dsimp only [disks]
  rw [dif_pos hc]
  exact hd ⟨c, hc⟩
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abEM
    {N : Set E} (hN : fF (id : E → E) N)
    (hconn : IsConnected (interior N)) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (H : E × ℝ → E) (hH : fF H (N ×ˢ Icc (-epsilon) epsilon))
    (hinj : ∀ t ∈ Icc (-epsilon) epsilon, InjOn (fun x => H (x, t)) N)
    (hfix : ∀ t ∈ Icc (-epsilon) epsilon,
      EqOn (fun x => H (x, t)) id (frontier N))
    (hzero : EqOn (fun x => H (x, 0)) id N) :
    ∀ t ∈ Icc (-epsilon) epsilon, (fun x => H (x, t)) '' N = N := by
  intro t ht
  have htime (s : ℝ) (hs : s ∈ Icc 0 1) : s * t ∈ Icc (-epsilon) epsilon := by
    have hup := mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
    have hlo := mul_nonneg hs.1 (sub_nonneg.mpr ht.1)
    have hrest := mul_nonneg (sub_nonneg.mpr hs.2) hepsilon
    constructor <;> nlinarith
  have abf (x : E) (hx : x ∈ N) :
      Qh (fun s : ℝ => H (x, s * t)) (Icc 0 1) :=
    hH.continuousOn.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
      (fun s hs => ⟨hx, htime s hs⟩)
  have hPL (s : ℝ) (hs : s ∈ Icc 0 1) :
      fF (fun x => H (x, s * t)) N := by
    have anc : fF (fun x : E => (x, s * t)) N :=
      hN.postcomp ((ContinuousAffineMap.id ℝ E).prod
        (ContinuousAffineMap.const ℝ E (s * t)))
    exact hH.comp anc (fun x hx => ⟨hx, htime s hs⟩)
  have hrange := abD1 hN.isCompact hconn
    (show (0 : ℝ) ≤ 1 by norm_num) (fun s x => H (x, s * t)) abf hPL
    (fun s hs => hinj _ (htime s hs)) (fun s hs => hfix _ (htime s hs))
    (by simpa only [zero_mul] using hzero)
  simpa only [one_mul] using hrange 1 ⟨zero_le_one, le_rfl⟩
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qe X]
theorem oG.abI4
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (c H C : Qb X V3)
    (lV : ∀ i, (e i).symm.trans c ∈ jz V3)
    (z : V3 →ᴬ[ℝ] V3) (d : V3 →ᴬ[ℝ] ℝ)
    (hzt : MapsTo z (H.symm.trans C).source c.target)
    (himage : ∀ y ∈ (H.symm.trans C).source, c.symm (z y) ∈ S)
    (oA : ∀ y (hy : y ∈ (H.symm.trans C).source),
      C (H.symm y) = cjm
        ((s.parametrization.symm ⟨c.symm (z y), himage y hy⟩ : V3), d y)) :
    H.symm.trans C ∈ jz V3 := by
  let U := (H.symm.trans C).source
  have hU : IsOpen U := (H.symm.trans C).open_source
  obtain ⟨q, hq, abR⟩ := s.abOj
    c lV (adV z hU) hzt himage
  have hp := hq.prod_mk (adV d hU)
  have hPL : k7
      (fun y => cjm (q y, d y)) U := by
    have h := abIk.comp hp
    simpa only [preimage_univ, inter_univ, Function.comp_def] using h
  apply (amL _).mpr
  apply hPL.congr
  intro y hy
  change cjm (q y, d y) = C (H.symm y)
  rw [oA y hy, abR y hy]
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Pointwise
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => closedBall (0 : V3) 1
local notation "S" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) (1 / 8)
local notation "C" => S ×ˢ I
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8 : ℝ) 1
local notation "Q" => closedBall (0 : V3) (7 / 8)
private theorem abMv : fF (id : V3 → V3) Q := by
  let a : V3 →ᴬ[ℝ] V3 :=
    ((7 / 8 : ℝ) • ContinuousLinearMap.id ℝ V3).toContinuousAffineMap
  have ha : Function.Injective a := smul_right_injective V3 (by norm_num : (7 / 8 : ℝ) ≠ 0)
  have hball := (arl : c8 V3 B S).affine_image
    a ha.injOn
  have himage : a '' B = Q := by
    change (7 / 8 : ℝ) • B = Q
    rw [smul_closedBall' (by norm_num : (7 / 8 : ℝ) ≠ 0)]
    norm_num
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  exact (hKs.trans himage) ▸
    (K.wY (ContinuousAffineMap.id ℝ V3)).afb hK
theorem abLM
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJS : J.space ⊆ S) :
    ∃ f : V3 → V3, fF f B ∧ InjOn f B ∧ MapsTo f B B ∧
      EqOn f id J.space ∧ ∀ x ∈ B, f x ∈ S ↔ x ∈ J.space := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3 B S)
  let L := K.aVZ B
  have hL : L.faces.Finite := K.a8i _ hK
  have hLs : L.space = S := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  obtain ⟨h, hPL, hh⟩ := L.iPE J hL hJ
    (hJS.trans hLs.symm.subset) (show (0 : ℝ) < 1 / 8 by norm_num)
  rw [hLs] at hPL hh
  have hbound : MapsTo h S I := fun x hx => (hh x hx).1
  obtain ⟨akv, hqi, hqm, ajO, e14, fc7⟩ :=
    abJC h hPL hbound
  let q := e4v h
  obtain ⟨c, hc, _, hcnorm, hc0⟩ := f6l
  have abMw := hc
  obtain ⟨fc, hfc, azf⟩ := abMw
  obtain ⟨g, hg, ag6⟩ := hc.symm
  have hgm : MapsTo g T C := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  have hfcm : MapsTo fc C T := by
    intro p hp
    rw [← azf ⟨p, hp⟩]
    exact (c ⟨p, hp⟩).property
  have hfg : LeftInvOn fc g T := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩, ← azf, c.apply_symm_apply]
  have hgf : LeftInvOn g fc C := by
    intro p hp
    rw [← azf ⟨p, hp⟩, ← ag6, c.symm_apply_apply]
  have m51 (x : V3) (hx : x ∈ T) : ‖x‖ = 1 - (g x).2 := by
    have hn := hcnorm (c.symm ⟨x, hx⟩)
    rw [c.apply_symm_apply, ag6] at hn
    exact hn
  have rkY (x : V3) (hx : x ∈ T) (hz : (g x).2 = 0) : (g x).1 = x := by
    have hv := hc0 ⟨g x, hgm hx⟩ hz
    rw [azf, hfg hx] at hv
    exact hv.symm
  let F : V3 → V3 := fc ∘ q ∘ g
  have akw : fF F T :=
    hfc.comp (akv.comp hg hgm) (fun x hx => hqm (hgm hx))
  have hFm : MapsTo F T T := fun x hx => hfcm (hqm (hgm hx))
  have hFi : InjOn F T := by
    intro x hx y hy hxy
    exact hfg.injOn hx hy (hqi (hgf.injOn (hqm (hgm hx)) (hqm (hgm hy)) hxy))
  have bEy (x : V3) (hx : x ∈ T) : ‖F x‖ = 1 - (q (g x)).2 := by
    have hn := hcnorm ⟨q (g x), hqm (hgm hx)⟩
    rwa [azf] at hn
  have hFQ (x : V3) (hx : x ∈ T) (hxQ : x ∈ Q) : F x = x := by
    have ht : (g x).2 = 1 / 8 := by
      have hb := mem_closedBall_zero_iff.mp hxQ
      have hd := m51 x hx
      have hl := hx.1
      linarith
    change fc (e4v h (g x)) = x
    rw [e14 _ (hgm hx) ht, hfg hx]
  have hST : S ⊆ T := by
    intro x hx
    change 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1
    rw [mem_sphere_zero_iff_norm.mp hx]
    norm_num
  have hFJ (x : V3) (hx : x ∈ J.space) : F x = x := by
    have hxS := hJS hx
    have hxT := hST hxS
    have ht : (g x).2 = 0 := by
      have hd := m51 x hxT
      rw [mem_sphere_zero_iff_norm.mp hxS] at hd
      linarith
    have hz : h (g x).1 = 0 := by
      rw [rkY x hxT ht]
      exact (hh x hxS).2.mpr hx
    change fc (e4v h (g x)) = x
    rw [fc7 _ (hgm hxT) hz, hfg hxT]
  have hFS (x : V3) (hx : x ∈ T) : F x ∈ S ↔ x ∈ J.space := by
    constructor
    · intro hxs
      have hn := mem_sphere_zero_iff_norm.mp hxs
      rw [bEy x hx] at hn
      have hzero : (q (g x)).2 = 0 := by linarith
      obtain ⟨ht, czH⟩ := (ajO _ (hgm hx)).mp hzero
      have hxS : x ∈ S := by
        apply mem_sphere_zero_iff_norm.mpr
        rw [m51 x hx, ht, sub_zero]
      rw [rkY x hx ht] at czH
      exact (hh x hxS).2.mp czH
    · intro hxJ
      rw [hFJ x hxJ]
      exact hJS hxJ
  let f : V3 → V3 := fun x => if x ∈ T then F x else x
  have hfT (x : V3) (hx : x ∈ T) : f x = F x := if_pos hx
  have hfQ (x : V3) (hx : x ∈ Q) : f x = x := by
    by_cases hxT : x ∈ T
    · rw [hfT x hxT, hFQ x hxT hx]
    · exact if_neg hxT
  have hcover : T ∪ Q = B := by
    ext x
    change ((7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1) ∨ x ∈ Q) ↔ x ∈ B
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    constructor
    · rintro (hx | hx)
      · exact hx.2
      · linarith
    · intro hx
      by_cases hl : 7 / 8 ≤ ‖x‖
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr (le_of_not_ge hl)
  have asx : fF f B := by
    rw [← hcover]
    exact bJZ
      (akw.congr (fun x hx => (hfT x hx).symm))
      (abMv.congr (fun x hx => (hfQ x hx).symm))
  refine ⟨f, asx, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    · rw [hfT x hxT, hfT y hyT] at hxy
      exact hFi hxT hyT hxy
    · have bx2 : f y = y := if_neg hyT
      rw [hfT x hxT, bx2] at hxy
      exact False.elim (hyT (hxy ▸ hFm hxT))
    · have hxval : f x = x := if_neg hxT
      rw [hxval, hfT y hyT] at hxy
      exact False.elim (hxT (hxy.symm ▸ hFm hyT))
    · simpa only [f, if_neg hxT, if_neg hyT] using hxy
  · intro x hx
    by_cases hxT : x ∈ T
    · rw [hfT x hxT]
      exact mem_closedBall_zero_iff.mpr (hFm hxT).2
    · simpa only [f, if_neg hxT] using hx
  · intro x hx
    exact (hfT x (hST (hJS hx))).trans (hFJ x hx)
  · intro x hx
    by_cases hxT : x ∈ T
    · rw [hfT x hxT]
      exact hFS x hxT
    · have hxS : x ∉ S := fun h => hxT (hST h)
      have hxJ : x ∉ J.space := fun h => hxS (hJS h)
      simp only [f, if_neg hxT, hxS, hxJ]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.afP
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem rkl
    {C : Set E} {D : Set F} {e : frontier C ≃ₜ frontier D}
    (he : e.f8) (hC : Qg C) (hD : Qg D)
    (gXm : Convex ℝ C) (iY0 : Convex ℝ D)
    (hC0 : (0 : E) ∈ interior C) (hD0 : (0 : F) ∈ interior D) :
    ∃ (g : E → F) (H : C ≃ₜ D), H.f8 ∧
      (∀ x : C, (H x : F) = g x) ∧ g 0 = 0 ∧
      ∀ (x : E) (hx : x ∈ frontier C) (t : ℝ), t ∈ Icc 0 1 →
        g (t • x) = t • (e ⟨x, hx⟩ : F) := by
  classical
  obtain ⟨f, ⟨K, hK, hKs, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hKs ▸ hx⟩ = e ⟨y, hKs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hf.afc hinj
  have hLs : L.space = frontier D := by
    rw [hf.akX, hKs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have aS4 := K.cLu gXm hC0 hKs.subset
  have bc9 : InjOn (NormedSpace.normalize : E → E) K.space := by
    rw [hKs]
    exact gXm.bNb hC0
  have a51 := L.cLu iY0 hD0 hLs.subset
  have bGU : InjOn (NormedSpace.normalize : F → F) L.space := by
    rw [hLs]
    exact iY0.bNb hD0
  have c5R := K.ei6 aS4 bc9 hC gXm hC0 hKs
  have cU1 := L.ei6 a51 bGU hD iY0 hD0 hLs
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hf.fsz hinj hK aS4 bc9 a51 bGU
  let G := (Homeomorph.setCongr c5R.symm).trans
    (H.trans (Homeomorph.setCongr cU1))
  have hG (x : C) : (G x : F) = g x := hH ⟨x, c5R.symm ▸ x.property⟩
  have anu : G.f8 := by
    refine ⟨g, ?_, hG⟩
    have h := hg.afb
      (SimplicialComplex.cU2 hK aS4 bc9)
    rwa [c5R] at h
  refine ⟨g, G, anu, hG, hg0, ?_⟩
  intro x hx t ht
  rw [hg.iLZ hg0 hbase (hKs.symm ▸ hx) ht, ← hef ⟨x, hx⟩]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem rkm
    {C : Set E} {D : Set F} (e : frontier C ≃ₜ frontier D)
    (g : E → F)
    (hrad : ∀ (x : E) (hx : x ∈ frontier C) (t : ℝ), t ∈ Icc 0 1 →
      g (t • x) = t • (e ⟨x, hx⟩ : F))
    {q : Set E} (hq : q ⊆ frontier C) :
    g '' convexJoin ℝ {0} q =
      convexJoin ℝ {0} ((fun x : frontier C => (e x : F)) ''
        ((Subtype.val : frontier C → E) ⁻¹' q)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, t, ht, rfl⟩ := (aTU q x).mp hx
    rw [hrad z (hq hz) t ht]
    exact (aTU _ _).mpr
      ⟨e ⟨z, hq hz⟩, ⟨⟨z, hq hz⟩, hz, rfl⟩, t, ht, rfl⟩
  · intro hy
    obtain ⟨z, ⟨w, hw, rfl⟩, t, ht, rfl⟩ :=
      (aTU _ y).mp hy
    refine ⟨t • (w : E), (aTU q _).mpr
      ⟨w, hw, t, ht, rfl⟩, ?_⟩
    exact hrad w w.property t ht
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rjO {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b) (F fp fn : (V2 × ℝ) → E)
    {w : ℝ} (hw : 0 < w)
    (hpp : fF fp (D2 ×ˢ Icc 0 w))
    (hnp : fF fn (D2 ×ˢ Icc 0 w))
    (hpi : InjOn fp (D2 ×ˢ Icc 0 w)) (hni : InjOn fn (D2 ×ˢ Icc 0 w))
    (hpm : MapsTo fp (D2 ×ˢ Icc 0 w) (P.map '' (D2 ×ˢ Icc (0 : ℝ) 1)))
    (hnm : MapsTo fn (D2 ×ˢ Icc 0 w) (P.map '' (D2 ×ˢ Icc (-1 : ℝ) 0)))
    (hpc : ∀ x : D2, fp ((x : V2), 0) = b x)
    (hnc : ∀ x : D2, fn ((x : V2), 0) = b x)
    (hpb : ∀ p ∈ D2 ×ˢ Icc 0 w, fp p ∈ frontier R ↔ p.1 ∈ Q2)
    (hnb : ∀ p ∈ D2 ×ˢ Icc 0 w, fn p ∈ frontier R ↔ p.1 ∈ Q2)
    (hpl : ∀ x ∈ Q2, ∀ t ∈ Icc 0 w, fp (x, t) = F (x, t))
    (hnl : ∀ x ∈ Q2, ∀ t ∈ Icc 0 w, fn (x, t) = F (x, -t)) :
    ∃ g : (V2 × ℝ) → E,
      fF g (D2 ×ˢ Icc (-w) w) ∧
      InjOn g (D2 ×ˢ Icc (-w) w) ∧ MapsTo g (D2 ×ˢ Icc (-w) w) R ∧
      (∀ p ∈ D2 ×ˢ Icc (-w) w, g p ∈ frontier R ↔ p.1 ∈ Q2) ∧
      (∀ x ∈ Q2, ∀ t ∈ Icc (-w) w, g (x, t) = F (x, t)) ∧
      ∀ x : D2, g ((x : V2), 0) = b x := by
  classical
  let A := D2 ×ˢ Icc (0 : ℝ) w
  let N := D2 ×ˢ Icc (-w) (0 : ℝ)
  let U := D2 ×ˢ Icc (-w) w
  have bmt : a9F.symm '' A = N := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change q.1 ∈ D2 ∧ -q.2 ∈ Icc (-w) 0
      exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
    · intro hp
      refine ⟨(p.1, -p.2), ⟨hp.1, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.2.1, hp.2.2]
      · change (p.1, - -p.2) = p
        simp only [neg_neg, Prod.eta]
  have hnt : fF (fn ∘ a9F) N := by
    have h := hnp.b72 a9F.toContinuousAffineEquiv
    change fF (fn ∘ a9F) (a9F.symm '' A) at h
    rwa [bmt] at h
  have hneg (p : V2 × ℝ) (hp : p ∈ N) : a9F p ∈ A :=
    ⟨hp.1, by change -p.2 ∈ Icc 0 w; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  let g : (V2 × ℝ) → E := fun p => if 0 ≤ p.2 then fp p else fn (a9F p)
  have hgp (p : V2 × ℝ) (hp : p ∈ A) : g p = fp p := if_pos hp.2.1
  have hgn (p : V2 × ℝ) (hp : p ∈ N) : g p = fn (a9F p) := by
    by_cases ht : 0 ≤ p.2
    · have he : p.2 = 0 := le_antisymm hp.2.2 ht
      have hpe : p = (p.1, (0 : ℝ)) := Prod.ext rfl he
      rw [hpe]
      change (if 0 ≤ (0 : ℝ) then fp (p.1, 0) else fn (a9F (p.1, 0))) =
        fn (p.1, -(0 : ℝ))
      rw [if_pos le_rfl, neg_zero, hpc ⟨p.1, hp.1⟩, hnc ⟨p.1, hp.1⟩]
    · exact if_neg ht
  have hcover : A ∪ N = U := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
      · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    · intro hp
      by_cases ht : 0 ≤ p.2
      · exact Or.inl ⟨hp.1, ht, hp.2.2⟩
      · exact Or.inr ⟨hp.1, hp.2.1, le_of_not_ge ht⟩
  have abw : fF g U := by
    rw [← hcover]
    exact bJZ (hpp.congr (fun p hp => (hgp p hp).symm))
      (hnt.congr (fun p hp => (hgn p hp).symm))
  have mD (p q : V2 × ℝ) (hp : p ∈ A) (hq : q ∈ A) (he : fp p = fn q) :
      p.2 = 0 ∧ q.2 = 0 := by
    have hyD : fp p ∈ D := P.mLV ▸
      And.intro (hpm hp) (he.symm ▸ hnm hq)
    let x := b.symm ⟨fp p, hyD⟩
    have hx : (b x : E) = fp p := congrArg Subtype.val (b.apply_symm_apply _)
    have hxA : ((x : V2), (0 : ℝ)) ∈ A := ⟨x.property, le_rfl, hw.le⟩
    have hp0 := hpi hp hxA ((hpc x).trans hx).symm
    have hq0 := hni hq hxA (he.symm.trans ((hpc x).trans hx).symm |>.trans
      ((hpc x).trans (hnc x).symm))
    exact ⟨congrArg Prod.snd hp0, congrArg Prod.snd hq0⟩
  refine ⟨g, abw, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    by_cases hpt : 0 ≤ p.2 <;> by_cases hqt : 0 ≤ q.2
    · exact hpi ⟨hp.1, hpt, hp.2.2⟩ ⟨hq.1, hqt, hq.2.2⟩
        ((hgp p ⟨hp.1, hpt, hp.2.2⟩).symm.trans
          (he.trans (hgp q ⟨hq.1, hqt, hq.2.2⟩)))
    · have hqN : q ∈ N := ⟨hq.1, hq.2.1, le_of_not_ge hqt⟩
      have rjP : p ∈ A := ⟨hp.1, hpt, hp.2.2⟩
      rw [hgp p rjP, hgn q hqN] at he
      have hz := (mD p _ rjP (hneg q hqN) he).2
      change -q.2 = 0 at hz
      exact False.elim (hqt (by linarith))
    · have hpN : p ∈ N := ⟨hp.1, hp.2.1, le_of_not_ge hpt⟩
      have rjQ : q ∈ A := ⟨hq.1, hqt, hq.2.2⟩
      rw [hgn p hpN, hgp q rjQ] at he
      have hz := (mD q _ rjQ (hneg p hpN) he.symm).2
      change -p.2 = 0 at hz
      exact False.elim (hpt (by linarith))
    · have hpN : p ∈ N := ⟨hp.1, hp.2.1, le_of_not_ge hpt⟩
      have hqN : q ∈ N := ⟨hq.1, hq.2.1, le_of_not_ge hqt⟩
      rw [hgn p hpN, hgn q hqN] at he
      exact a9F.injective (hni (hneg p hpN) (hneg q hqN) he)
  · intro p hp
    by_cases ht : 0 ≤ p.2
    · have hpA : p ∈ A := ⟨hp.1, ht, hp.2.2⟩
      rw [hgp p hpA]
      obtain ⟨z, hz, he⟩ := hpm hpA
      exact he ▸ P.inside ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    · have hpN : p ∈ N := ⟨hp.1, hp.2.1, le_of_not_ge ht⟩
      rw [hgn p hpN]
      obtain ⟨z, hz, he⟩ := hnm (hneg p hpN)
      exact he ▸ P.inside ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  · intro p hp
    by_cases ht : 0 ≤ p.2
    · have hpA : p ∈ A := ⟨hp.1, ht, hp.2.2⟩
      rw [hgp p hpA]
      exact hpb p hpA
    · have hpN : p ∈ N := ⟨hp.1, hp.2.1, le_of_not_ge ht⟩
      rw [hgn p hpN]
      exact hnb _ (hneg p hpN)
  · intro x hx t ht
    by_cases ht0 : 0 ≤ t
    · rw [hgp (x, t) ⟨sphere_subset_closedBall hx, ht0, ht.2⟩]
      exact hpl x hx t ⟨ht0, ht.2⟩
    · rw [hgn (x, t) ⟨sphere_subset_closedBall hx, ht.1, le_of_not_ge ht0⟩]
      change fn (x, -t) = F (x, t)
      rw [hnl x hx (-t) ⟨by linarith, by linarith [ht.1]⟩, neg_neg]
  · intro x
    exact (hgp ((x : V2), 0) ⟨x.property, le_rfl, hw.le⟩).trans (hpc x)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem m5a {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b) (a : E ≃ᴬ[ℝ] V3)
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) (a '' R))
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 8 ∧
      MapsTo F (Q2 ×ˢ Icc (-w) w)
        (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) := by
  have hopen := m5b a hR
    zero_lt_one P.map P.afd P.injective P.inside P.proper
  have bYx : IsClosed R := by
    have h := hR.closed.preimage a.continuous
    simpa only [preimage_image_eq _ a.injective] using h
  let i0 : I := ⟨0, by norm_num⟩
  let f : Q2 × I → R := fun p => ⟨F ((p.1 : V2), (p.2 : ℝ)),
    bYx.frontier_subset (bDQ ⟨p.1.property, p.2.property⟩)⟩
  have hf : Qf f := by
    apply Continuous.subtype_mk
    exact hF.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.property, p.2.property⟩)
  let U := f ⁻¹' ((Subtype.val : R → E) ⁻¹'
    (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)))
  have hU : IsOpen U := hopen.preimage hf
  have hbase : (univ : Set Q2) ×ˢ {i0} ⊆ U := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht' : t = i0 := ht
    subst t
    change F ((x : V2), 0) ∈ P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)
    rw [hcenter x x.property]
    exact mem_image_of_mem P.map ⟨sphere_subset_closedBall x.property, by norm_num⟩
  let : CompactSpace Q2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  obtain ⟨u, v, _, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hbase
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv i0 (h0v (mem_singleton i0))
  let w := min (r / 2) (1 / 8 : ℝ)
  have hw : 0 < w := lt_min (half_pos hr) (by norm_num)
  have hwr : w < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have biW : w ≤ (1 / 8 : ℝ) := min_le_right _ _
  refine ⟨w, hw, biW, ?_⟩
  intro p hp
  have htI : p.2 ∈ I := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let t : I := ⟨p.2, htI⟩
  have htv : t ∈ v := hrv (by
    change dist p.2 (0 : ℝ) < r
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hp.2).trans_lt hwr)
  have h := huv (show ((⟨p.1, hp.1⟩ : Q2), t) ∈ u ×ˢ v from
    ⟨hu (mem_univ _), htv⟩)
  exact h
theorem knU {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b)
    (F : (V2 × ℝ) → E)
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    {w : ℝ} (biW : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    ∃ j : E → (V2 × ℝ),
      fF j (P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ p ∈ D2 ×ˢ Icc (-1 : ℝ) 1, j (P.map p) = p) ∧
      (∀ y ∈ P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1), P.map (j y) = y) ∧
      (∀ p ∈ Q2 ×ˢ Icc (-w) w, j (F p) ∈ Q2 ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ Q2, j (F (x, 0)) = (x, 0)) ∧
      ∀ p ∈ Q2 ×ˢ Icc (-w) w, (j (F p)).2 = 0 ↔ p.2 = 0 := by
  obtain ⟨H, hH, hHv⟩ := P.afd.akI P.injective
  obtain ⟨j, hj, hjv⟩ := hH.symm
  have hjP (p : V2 × ℝ) (hp : p ∈ D2 ×ˢ Icc (-1 : ℝ) 1) :
      j (P.map p) = p := by
    rw [← hHv ⟨p, hp⟩, ← hjv, H.symm_apply_apply]
  have hPj (y : E) (hy : y ∈ P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1)) :
      P.map (j y) = y := by
    rw [← hjv ⟨y, hy⟩, ← hHv, H.apply_symm_apply]
  have cQ : Q2 ×ˢ Icc (-w) w ⊆ Q2 ×ˢ I := fun p hp =>
    ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have jU (p : V2 × ℝ) (hp : p ∈ Q2 ×ˢ Icc (-w) w) :
      j (F p) ∈ Q2 ×ˢ Ioo (-1 : ℝ) 1 := by
    obtain ⟨z, hz, hfz⟩ := sW hp
    have hzC : z ∈ D2 ×ˢ Icc (-1 : ℝ) 1 := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    rw [← hfz, hjP z hzC]
    exact ⟨(P.proper z hzC).mp (hfz.symm ▸ bDQ (cQ hp)), hz.2⟩
  have hzero (x : V2) (hx : x ∈ Q2) : j (F (x, 0)) = (x, 0) := by
    rw [hcenter x hx]
    exact hjP (x, 0) ⟨sphere_subset_closedBall hx, by norm_num⟩
  refine ⟨j, hj, hjP, hPj, jU, hzero, ?_⟩
  intro p hp
  constructor
  · intro hz
    have hc := jU p hp
    have hFp : F p ∈ P.map '' (D2 ×ˢ Icc (-1 : ℝ) 1) :=
      image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) (sW hp)
    have hFc : F ((j (F p)).1, 0) = F p := by
      rw [hcenter _ hc.1]
      have he : ((j (F p)).1, (0 : ℝ)) = j (F p) := by
        apply Prod.ext
        · rfl
        · exact hz.symm
      rw [he]
      exact hPj _ hFp
    have he := awv (show ((j (F p)).1, (0 : ℝ)) ∈ Q2 ×ˢ I from
      ⟨hc.1, by norm_num⟩) (cQ hp) hFc
    exact (congrArg Prod.snd he).symm
  · intro ht
    have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
    rw [he, hzero p.1 hp.1]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem abKY
    {E F X β : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Qe X]
    {d : β → Qb X F} {f g : E → X} {S : Set E}
    (hf : e5 d f S) (heq : EqOn f g S) :
    e5 d g S := by
  refine ⟨hf.continuousOn.congr heq.symm, ?_⟩
  intro x
  obtain ⟨i, K, U, hK, hKS, hU, hxU, hUK, hfK, aae⟩ := hf.coordinates x
  refine ⟨i, K, U, hK, hKS, hU, hxU, hUK, ?_, ?_⟩
  · intro y hy
    rw [← heq (hKS hy)]
    exact hfK hy
  · exact aae.congr (fun y hy => congrArg (d i) (heq (hKS hy)))
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)}
  {E α β : Type*} [Qa E] [Qc ℝ E]
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "C" => closedBall (0 : V) 1
local notation "R" => p7 ι κ L
theorem m5j
    (h : V → E)
    (e : α → Qb (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qb (lY ι κ L) (Fin 3 → ℝ))
    (hd : aex ι κ L d)
    (p : Qb V V) (hps : p.source = univ)
    (dJQ : k7 p.symm p.target)
    (A : V ≃ₜ V) (G : D ≃ₜ D) (hA : ∀ y : D, A (p y) = p (G y))
    (P : Set V) (rkn : EqOn p id P) (hPD : P ⊆ D)
    (i : α) (b : (Fin 3 → ℝ) →ᴬ[ℝ] E)
    (lC : ∀ y ∈ P, aU8 ι κ L y ∈ (e i).source)
    (oA : ∀ y ∈ P, h y = b (e i (aU8 ι κ L y)))
    (Q : V ≃ₜ V) (akn : fF Q C)
    (cMV : ∀ x, 2 ≤ ‖x‖ → Q x = x)
    (ei7 : ∀ x ∈ Dᶜ ∪ frontier D, Q x = x)
    (bBh : MapsTo Q C (A '' P)) :
    ∃ data : m5i ι κ L h e d p A,
      data.ei8 = P := by
  classical
  have hpre (x : V) (hx : x ∈ C) : ∃ y : D,
      p (G y) = Q x ∧ p.symm (Q x) = (G y : V) := by
    obtain ⟨y, hy, heq⟩ := bBh hx
    let yD : D := ⟨y, hPD hy⟩
    have hpy : p yD = y := rkn hy
    have hGQ : p (G yD) = Q x := by
      rw [← hA yD, hpy]
      exact heq
    refine ⟨yD, hGQ, ?_⟩
    rw [← hGQ]
    exact p.left_inv (hps.symm ▸ mem_univ (G yD : V))
  have hQt : MapsTo Q C p.target := by
    intro x hx
    obtain ⟨y, hGy, _⟩ := hpre x hx
    rw [← hGy]
    exact p.mapsTo (hps.symm ▸ mem_univ (G y : V))
  have abKZ := hd.abK0 p dJQ Q akn hQt
  have lyL (x : V) (hx : x ∈ C) :
      aU8 ι κ L (p.symm (Q x)) ∈ R := by
    obtain ⟨y, _, hy⟩ := hpre x hx
    rw [hy]
    exact (dhL ι κ L (G y)).property
  let z : R := dhL ι κ L ⟨0, by intro j _; simp⟩
  let q : V → R := fun x =>
    if hx : aU8 ι κ L (p.symm (Q x)) ∈ R then
      ⟨aU8 ι κ L (p.symm (Q x)), hx⟩ else z
  have hq (x : V) (hx : x ∈ C) :
      (q x : lY ι κ L) =
        aU8 ι κ L (p.symm (Q x)) := by
    simp only [q, dif_pos (lyL x hx)]
  have akv : e5 d
      (fun x => (q x : lY ι κ L)) C :=
    abKY abKZ (fun x hx => (hq x hx).symm)
  have aVd : Qh q C :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  exact ⟨{
    ei8 := P
    eio := rkn
    knS := hPD
    bfP := i
    knT := b
    rko := lC
    rkp := oA
    normalization := Q
    rkq := akn
    rkr := cMV
    rks := ei7
    placement := bBh
    quotient := q
    m5t := aVd
    rkt := hq
    rku := akv
  }, rfl⟩
end PoincareMT.aY
end
section
open Set Module
namespace PoincareMT.aY
def afV : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.pi univ fun _ =>
    (AddSubgroup.zmultiples (4 * (16 : ℝ))).toIntSubmodule
private noncomputable def iYN : Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).unitsSMul fun _ =>
    Units.mk0 (4 * (16 : ℝ)) (by norm_num)
private theorem abIZ (x : Fin 3 → ℝ) (i : Fin 3) :
    iYN.repr x i = (1 / 64 : ℝ) * x i := by
  simp [iYN, Basis.repr_unitsSMul, Pi.basisFun_repr, Units.smul_def]
  norm_num
private theorem rjx :
    afV = Submodule.span ℤ (range iYN) := by
  ext x
  rw [iYN.mem_span_iff_repr_mem ℤ x]
  change (∀ i ∈ (univ : Set (Fin 3)),
    x i ∈ AddSubgroup.zmultiples (4 * (16 : ℝ))) ↔ _
  simp only [mem_univ, forall_const, AddSubgroup.mem_zmultiples_iff,
    abIZ, mem_range]
  constructor
  · intro hx i
    obtain ⟨n, hn⟩ := hx i
    refine ⟨n, ?_⟩
    change (n : ℝ) = (1 / 64 : ℝ) * x i
    rw [← hn, zsmul_eq_mul]
    ring
  · intro hx i
    obtain ⟨n, hn⟩ := hx i
    refine ⟨n, ?_⟩
    change (n : ℝ) = (1 / 64 : ℝ) * x i at hn
    rw [zsmul_eq_mul]
    nlinarith
instance : DiscreteTopology afV := by
  rw [rjx]
  infer_instance
instance : IsZLattice ℝ afV := by
  refine ⟨?_⟩
  rw [rjx]
  exact ZSpan.span_top iYN
private noncomputable def abI0 :
    ((Fin 3 → ℝ) ⧸ afV.toAddSubgroup) ≃ₜ
      (Fin 3 → bjR.Circle) := by
  let m : Fin 3 → Submodule ℤ ℝ := fun _ =>
    (AddSubgroup.zmultiples (4 * (16 : ℝ))).toIntSubmodule
  let e := Submodule.quotientPi m
  refine
    { toEquiv := e.toEquiv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hq : IsOpenQuotientMap (QuotientAddGroup.mk : (Fin 3 → ℝ) →
        (Fin 3 → ℝ) ⧸ afV.toAddSubgroup) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    apply hq.continuous_comp_iff.mp
    change Continuous (fun x : Fin 3 → ℝ => fun i =>
      (QuotientAddGroup.mk (x i) : bjR.Circle))
    exact continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  · have hpi : IsOpenQuotientMap (fun x : Fin 3 → ℝ => fun i =>
        (QuotientAddGroup.mk (x i) : bjR.Circle)) :=
      IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk)
    apply hpi.continuous_comp_iff.mp
    change Continuous (fun x : Fin 3 → ℝ =>
      e.symm (fun i => (QuotientAddGroup.mk (x i) : bjR.Circle)))
    have he : (fun x : Fin 3 → ℝ =>
        e.symm (fun i => (QuotientAddGroup.mk (x i) : bjR.Circle))) =
        (QuotientAddGroup.mk : (Fin 3 → ℝ) →
          (Fin 3 → ℝ) ⧸ afV.toAddSubgroup) := by
      funext x
      exact e.symm_apply_apply (afV.mkQ x)
    rw [he]
    exact QuotientAddGroup.continuous_mk
private def abI1 :
    (Fin 3 → bjR.Circle) ≃ₜ
      ((bjR.Circle × bjR.Circle) × bjR.Circle) where
  toFun x := ((x 0, x 1), x 2)
  invFun z := ![z.1.1, z.1.2, z.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk
    (continuous_apply 2)
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd
noncomputable def e4s :
    ((Fin 3 → ℝ) ⧸ afV.toAddSubgroup) ≃ₜ
      ((bjR.Circle × bjR.Circle) × bjR.Circle) :=
  abI0.trans abI1
theorem rjy (x : Fin 3 → ℝ) :
    e4s (QuotientAddGroup.mk x) =
      (((x 0 : bjR.Circle), (x 1 : bjR.Circle)),
        (x 2 : bjR.Circle)) := rfl
theorem abI2 :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    e4s
      (QuotientAddGroup.mk (fun _ : Fin 3 => (32 : ℝ))) =
      AddCircle.bRf (4 * (16 : ℝ)) 0 := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  rw [rjy, AddCircle.m4R]
  norm_num
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem abNo
    {E X Y : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X] [T2Space X] [CompactSpace X]
    [Qe Y] (Q : Qb E X)
    (h0 : (0 : E) ∈ Q.source) (hdim : 2 < Module.finrank ℝ E)
    (j : Y → X) (hj : Topology.IsEmbedding j) (dui : range j = {Q 0}ᶜ) :
    bKn Y := by
  intro C hC
  have hA : Qg (j '' C) := hC.image hj.continuous
  have hqA : Q 0 ∉ j '' C := by
    intro hq
    have hr : Q 0 ∈ range j := image_subset_range j C hq
    rw [dui] at hr
    exact hr (mem_singleton _)
  obtain ⟨K, hK, hAK, hqK, hsc⟩ :=
    Q.abNp hdim h0 hA hqA
  let D : Set Y := j ⁻¹' K
  have hKrange : K ⊆ range j := by
    rw [dui]
    intro x hx
    exact fun heq => hqK ((mem_singleton_iff.mp heq) ▸ hx)
  have hD : Qg D := hj.isInducing.isCompact_preimage' hK hKrange
  have hCD : C ⊆ interior D := by
    intro x hx
    apply (isOpen_interior.preimage hj.continuous).subset_interior_iff.mpr
      (preimage_mono interior_subset)
    exact hAK (mem_image_of_mem j hx)
  have bMd : j '' Dᶜ = Kᶜ \ {Q 0} := by
    change j '' (j ⁻¹' K)ᶜ = Kᶜ \ {Q 0}
    rw [← preimage_compl, image_preimage_eq_inter_range, dui]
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
end PoincareMT.aY
end
section
open Set Geometry NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abG8
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hconn : (K.link 0).lJ.pZ.Connected)
    (A : E →ₗ[ℝ] ℝ)
    (knu : ((K.link 0).space ∩ {x | A x = 0}).ncard = 2)
    (gW7 : ∃ x ∈ (K.link 0).space, A x < 0)
    (gW8 : ∃ x ∈ (K.link 0).space, 0 < A x)
    {C : Set E} (hC : Qg C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    (hlocal : K.space ∩ C = (K.jZ 0).space ∩ C)
    {ι : Type*} [Finite ι] [Nonempty ι] (Z : ι → E →ₗ[ℝ] ℝ)
    (hZ : ∀ i, Z i ≠ 0) (hrep : C = {x | ∀ i, Z i x ≤ 1})
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJC : J.space = frontier C)
    (a : Bool → E) (ha : ∀ j, a j ∈ K.space)
    (haC : ∀ j, a j ∈ interior C)
    (hdir : normalize (a false) ≠ normalize (a true))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (ju : ∀ j x, (L j x).1.1 = A x)
    (σ : Bool → ℝ) (hσ : ∀ j, σ j ≠ 0)
    (hLa : ∀ j, L j (a j) = ((0, σ j), 0)) :
    ∃ (B : SimplicialComplex ℝ E) (n : ℕ) (P : Polygon E (n + 3))
      (p : Bool → E) (ρ : Bool → ℝ),
      B.faces.Finite ∧ B.space = C ∧ P.vH ∧ Function.Injective P ∧
      P.boundary ℝ = frontier C ∩ K.space ∧
      C ∩ K.space = convexJoin ℝ {0} (P.boundary ℝ) ∧
      (∀ j, p j ∈ frontier C ∧ p j ∈ (K.jZ 0).space ∧
        1 < ρ j ∧ p j = ρ j • a j) ∧
      p false ≠ p true ∧
      P.boundary ℝ ∩ {x | A x = 0} = {p false, p true} ∧
      (∃ x ∈ P.boundary ℝ, A x < 0) ∧ ∃ x ∈ P.boundary ℝ, 0 < A x := by
  classical
  have dDE (j : Bool) : a j ∈ (K.jZ 0).space :=
    (hlocal.subset ⟨ha j, interior_subset (haC j)⟩).1
  have hrad (j : Bool) := hC.abG9 hcv hzero
    (L j) (interior_subset (haC j)) (hσ j) (hLa j)
  choose p ρ hpC hρ hpa _ _ hstrict using hrad
  have aLe (j : Bool) : 0 < ρ j := zero_lt_one.trans_le (hρ j)
  have aJo (j : Bool) : p j ∈ (K.jZ 0).space :=
    K.abHa hC.isClosed hcv hzero hdisj
      (dDE j) (hpC j) (aLe j) (hpa j)
  have hpne : p false ≠ p true := by
    intro heq
    have h := congrArg (normalize : E → E) heq
    rw [hpa false, hpa true, normalize_smul_of_pos (aLe false),
      normalize_smul_of_pos (aLe true)] at h
    exact hdir h
  have hpzero (j : Bool) : A (p j) = 0 := by
    have hazero : A (a j) = 0 := by
      rw [← ju j (a j), hLa j]
    rw [hpa j, map_smul, hazero, smul_zero]
  obtain ⟨m, Q, hQi, hQ, cw4⟩ :=
    K.iRq hK hpure k9 0 hconn
  obtain ⟨n, P, hPi, hP, hPb⟩ :=
    K.knp hK Q hQ hQi cw4
      hC hcv hzero hdisj Z hZ hrep
  have hPS : P.boundary ℝ = frontier C ∩ K.space := by
    rw [hPb]
    ext x
    constructor
    · intro hx
      exact ⟨hx.2, zV
        (show K.jZ 0 ≤ K from fun _ ht => ht.1) hx.1⟩
    · intro hx
      exact ⟨(hlocal.subset ⟨hx.2, hC.isClosed.frontier_subset hx.1⟩).1, hx.1⟩
  have abHb : P.boundary ℝ = frontier C ∩
      normalize ⁻¹' (normalize '' (K.link 0).space) := by
    rw [hPb]
    exact (K.gW9 hC.isClosed hcv hzero hdisj).symm
  obtain ⟨riX, abH, mo⟩ :=
    hC.abHc hcv hzero K.fsN
      K.ciF abHb A
  have riY (j : Bool) : p j ∈ P.boundary ℝ ∩ {x | A x = 0} :=
    ⟨hPb.symm.subset ⟨aJo j, hpC j⟩, hpzero j⟩
  have a35 : P.boundary ℝ ∩ {x | A x = 0} = {p false, p true} := by
    apply Eq.symm
    refine Set.eq_of_subset_of_ncard_le
      (pair_subset (riY false) (riY true)) ?_ ?_
    · rw [riX, knu, ncard_pair hpne]
    · exact finite_of_ncard_ne_zero (by rw [riX, knu]; norm_num)
  have bIh : ((K.jZ 0).space ∩ frontier C).Nonempty :=
    ⟨p false, aJo false, hpC false⟩
  have hcone : convexJoin ℝ {0} (P.boundary ℝ) = K.space ∩ C := by
    rw [hPb, K.gQA hC hcv hzero hdisj bIh]
    exact hlocal.symm
  have hlin := J.cLu hcv hzero hJC.subset
  have hnorm : InjOn (normalize : E → E) J.space :=
    (hcv.bNb hzero).mono hJC.subset
  let B := J.aNl hlin hnorm
  have hB : B.faces.Finite := cU2 hJ hlin hnorm
  have hBC : B.space = C := J.ei6 hlin hnorm hC hcv hzero hJC
  exact ⟨B, n, P, p, ρ, hB, hBC, hP, hPi, hPS,
    (inter_comm C K.space).trans hcone.symm,
    fun j => ⟨hpC j, aJo j, hstrict j (haC j), hpa j⟩,
    hpne, a35, abH.mpr gW7, mo.mpr gW8⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E V ι : Type*} [Qe M]
  [Qa E] [Qc ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
theorem abQj
    (e : ι → Qb M E) {C : Set M}
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) (H : C ≃ₜ K.space)
    (r8 : ∀ x : C, ∃ (i : ι) (U : Set M) (a : V →ᴬ[ℝ] E),
      IsOpen U ∧ (x : M) ∈ U ∧ U ⊆ (e i).source ∧
      ∀ y : C, (y : M) ∈ U → e i y = a (H y)) :
    ∃ (L : SimplicialComplex ℝ V) (G : L.space ≃ₜ C),
      L.faces.Finite ∧ L.aqi K ∧
      ∀ s ∈ L.faces, ∃ (i : ι) (a : V →ᴬ[ℝ] E),
        (∀ y : L.space, (y : V) ∈ convexHull ℝ (s : Set V) →
          (G y : M) ∈ (e i).source ∧ e i (G y) = a y) ∧
        InjOn a (convexHull ℝ (s : Set V)) ∧
        AffineIndependent ℝ (fun y : s => a y) := by
  classical
  choose i U a hU hxU hUs ha using r8
  let W : C → Set K.space := fun x => (fun y => (H.symm y : M)) ⁻¹' U x
  have hW (x : C) : IsOpen (W x) :=
    (hU x).preimage (continuous_subtype_val.comp H.symm.continuous)
  have hcover (y : K.space) : ∃ x, y ∈ W x := ⟨H.symm y, hxU (H.symm y)⟩
  obtain ⟨L, hL, hLK, ac6⟩ := K.fv8 hK W hW hcover
  let G : L.space ≃ₜ C := (Homeomorph.setCongr hLK.aaN).trans H.symm
  refine ⟨L, G, hL, hLK, ?_⟩
  intro s hs
  obtain ⟨p, hp⟩ := L.nonempty_of_mem_faces hs
  have hpL : {p} ∈ L.faces :=
    L.down_closed hs (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
  obtain ⟨x, ab8⟩ := ac6 p hpL
  have bb5 : s ∈ (L.ags {p}).faces := by
    refine ⟨hs, ?_⟩
    simpa only [Finset.singleton_union, Finset.insert_eq_of_mem hp] using hs
  have amm (y : L.space) (hy : (y : V) ∈ convexHull ℝ (s : Set V)) :
      (G y : M) ∈ U x :=
    ab8 ⟨y, hLK.aaN ▸ y.property⟩
      ((L.ags {p}).convexHull_subset_space bb5 hy)
  have oA (y : L.space) (hy : (y : V) ∈ convexHull ℝ (s : Set V)) :
      e (i x) (G y) = a x y := by
    calc
      e (i x) (G y) = a x (H (G y)) := ha x (G y) (amm y hy)
      _ = a x y := by
        change a x (H (H.symm ((Homeomorph.setCongr hLK.aaN) y))) = a x y
        rw [H.apply_symm_apply]
        rfl
  have hinj : InjOn (a x) (convexHull ℝ (s : Set V)) := by
    intro y hy z hz heq
    let y' : L.space := ⟨y, L.convexHull_subset_space hs hy⟩
    let z' : L.space := ⟨z, L.convexHull_subset_space hs hz⟩
    have jU : e (i x) (G y') = e (i x) (G z') :=
      (oA y' hy).trans (heq.trans (oA z' hz).symm)
    have aAW : G y' = G z' := Subtype.ext
      ((e (i x)).injOn (hUs x (amm y' hy)) (hUs x (amm z' hz)) jU)
    exact congrArg Subtype.val (G.injective aAW)
  refine ⟨i x, a x, fun y hy => ⟨hUs x (amm y hy), oA y hy⟩, hinj, ?_⟩
  apply (a x).toAffineMap.c4o (L.indep hs)
  change InjOn (a x) (convexHull ℝ (range ((↑) : s → V)))
  rw [show range ((↑) : s → V) = (s : Set V) from Subtype.range_coe]
  exact hinj
theorem abKO
    [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : Qg A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (t : Finset A) (C : Set M) (L : SimplicialComplex ℝ (t → ℝ × E))
      (G : L.space ≃ₜ C), Qg C ∧ A ⊆ interior C ∧ C ⊆ W ∧
      L.faces.Finite ∧
      ∀ s ∈ L.faces, ∃ (i : ι) (a : (t → ℝ × E) →ᴬ[ℝ] E),
        (∀ y : L.space, (y : t → ℝ × E) ∈ convexHull ℝ (s : Set (t → ℝ × E)) →
          (G y : M) ∈ (e i).source ∧ e i (G y) = a y) ∧
        InjOn a (convexHull ℝ (s : Set (t → ℝ × E))) ∧
        AffineIndependent ℝ (fun y : s => a y) := by
  classical
  obtain ⟨t, F, C, K, H, hC, hAC, hCW, hK, _, _, hHF, r8⟩ :=
    dgH e lV hcover hA hW hAW
  have dlr (x : C) : ∃ (i : ι) (U : Set M) (a : (t → ℝ × E) →ᴬ[ℝ] E),
      IsOpen U ∧ (x : M) ∈ U ∧ U ⊆ (e i).source ∧
      ∀ y : C, (y : M) ∈ U → e i y = a (H y) := by
    obtain ⟨i, U, a, hU, hx, hUs, ha⟩ := r8 x x.property
    refine ⟨i, U, a, hU, hx, hUs, fun y hy => ?_⟩
    rw [hHF y]
    exact (ha hy).symm
  obtain ⟨L, G, hL, _, q7⟩ :=
    abQj e K hK H dlr
  exact ⟨t, C, L, G, hC, hAC, hCW, hL, q7⟩
end OpenPartialHomeomorph
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {T N E : Type*}
  [Qa T] [Qc ℝ T] [FiniteDimensional ℝ T]
  [Qa N] [Qc ℝ N]
  [Qa E] [Qc ℝ E]
theorem abP6
    {D : Set T} (h : closedBall (0 : T) 1 ≃ₜ D) (hh : h.f8)
    (dQ : (T × N) ≃ᴬ[ℝ] E)
    {U V P : Set E} (hU : IsOpen U) (hV : IsOpen V) (hP : IsClosed P)
    (hDV : ∀ x ∈ D, dQ (x, 0) ∈ V)
    (hDP : ∀ x ∈ interior D, dQ (x, 0) ∉ P)
    (cW : ∀ x : closedBall (0 : T) 1,
      ‖(x : T)‖ = 1 → dQ ((h x : T), 0) ∈ U) :
    ∃ (H : OpenPartialHomeomorph T T) (a b delta : ℝ),
      H.source = ball 0 1 ∧ H.target = interior D ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x : closedBall (0 : T) 1, H x = (h x : T)) ∧
      a ∈ Ioo 0 b ∧ b < 1 ∧ 0 < delta ∧
      (∀ x ∈ closedBall (0 : T) 1, a ≤ ‖x‖ → dQ (H x, 0) ∈ U) ∧
      dQ '' ((H '' closedBall (0 : T) b) ×ˢ closedBall (0 : N) (2 * delta)) ⊆ V \ P ∧
      dQ '' ((H '' sphere (0 : T) a) ×ˢ closedBall (0 : N) (2 * delta)) ⊆ U := by
  classical
  let C := closedBall (0 : T) 1
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : C → E := fun x => dQ ((h x : T), 0)
  have hf : Qf f := dQ.continuous.comp
    ((continuous_subtype_val.comp h.continuous).prodMk continuous_const)
  let B : Set C := f ⁻¹' Uᶜ
  have hB : Qg B := (hU.isClosed_compl.preimage hf).isCompact
  have hnorm (x : C) (hx : x ∈ B) : ‖(x : T)‖ < 1 := by
    have hle := mem_closedBall_zero_iff.mp x.property
    apply lt_of_le_of_ne hle
    intro heq
    exact hx (cW x heq)
  obtain ⟨a, ha, haU⟩ : ∃ a : ℝ, a ∈ Ioo 0 1 ∧
      ∀ x : C, a ≤ ‖(x : T)‖ → f x ∈ U := by
    rcases B.eq_empty_or_nonempty with gPj | bu2
    · refine ⟨1 / 2, by norm_num, ?_⟩
      intro x _
      by_contra hx
      have hxB : x ∈ B := hx
      rw [gPj] at hxB
      exact hxB
    · obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn bu2
        (continuous_norm.comp continuous_subtype_val).continuousOn
      obtain ⟨a, hxa, ha1⟩ := exists_between (hnorm x hx)
      refine ⟨a, ⟨lt_of_le_of_lt (norm_nonneg _) hxa, ha1⟩, ?_⟩
      intro y hay
      by_contra hy
      have hyB : y ∈ B := hy
      exact (not_lt_of_ge (hay.trans (hmax hyB))) hxa
  obtain ⟨H, hHs, hHt, hH, hHi, _, _, anh, _⟩ := hh.ftn rfl
  rw [interior_closedBall (0 : T) one_ne_zero] at hHs
  let b : ℝ := (a + 1) / 2
  have hab : a < b := by dsimp only [b]; linarith [ha.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [ha.2]
  have fX6 : closedBall (0 : T) b ⊆ H.source := by
    intro x hx
    rw [hHs, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt hb1
  have abP7 : sphere (0 : T) a ⊆ H.source := by
    intro x hx
    rw [hHs, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]
    exact ha.2
  have hclosed : Qg (H '' closedBall (0 : T) b) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (H.continuousOn_toFun.mono fX6)
  have aaW : Qg (H '' sphere (0 : T) a) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (H.continuousOn_toFun.mono abP7)
  have abP8 : ∀ y ∈ H '' closedBall (0 : T) b, dQ (y, 0) ∈ V \ P := by
    rintro _ ⟨x, hx, rfl⟩
    have hxD : H x ∈ interior D := hHt ▸ H.map_source (fX6 hx)
    exact ⟨hDV _ (interior_subset hxD), hDP _ hxD⟩
  have kov (x : T) (hx : x ∈ closedBall (0 : T) 1)
      (hax : a ≤ ‖x‖) : dQ (H x, 0) ∈ U := by
    rw [anh ⟨x, hx⟩]
    exact haU ⟨x, hx⟩ hax
  have abP9 : ∀ y ∈ H '' sphere (0 : T) a, dQ (y, 0) ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxa := mem_sphere_zero_iff_norm.mp hx
    exact kov x (mem_closedBall_zero_iff.mpr (hxa.trans_le ha.2.le)) hxa.ge
  obtain ⟨rV, hrV, m6M⟩ := dQ.continuous.kgF
    hclosed (hV.inter hP.isOpen_compl) abP8
  obtain ⟨rU, hrU, m6N⟩ := dQ.continuous.kgF
    aaW hU abP9
  let delta : ℝ := min rV rU / 4
  have hd : 0 < delta := div_pos (lt_min hrV hrU) (by norm_num)
  have hdV : 2 * delta ≤ rV := by
    dsimp only [delta]
    nlinarith [min_le_left rV rU, min_le_right rV rU]
  have hdU : 2 * delta ≤ rU := by
    dsimp only [delta]
    nlinarith [min_le_left rV rU, min_le_right rV rU]
  refine ⟨H, a, b, delta, hHs, hHt, hH, hHi, anh,
    ⟨ha.1, hab⟩, hb1, hd, kov, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact m6M ⟨hx.1, closedBall_subset_closedBall hdV hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact m6N ⟨hx.1, closedBall_subset_closedBall hdU hx.2⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
noncomputable def bud (x : cZ) : e8 :=
  (aAq x, ‖x‖ - 1)
theorem mzU :
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ bud
      ({0}ᶜ : Set cZ) := by
  apply f4U.prodMk
  intro x hx
  have hn : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x := contDiffAt_norm ℝ hx
  exact (hn.sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
theorem qFW {A : Type u} [Qe A] [T2Space A]
    (C : e8 → A)
    (hC : Qh C (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
    {S : Set A} (agO : ∀ z : aZ, C (z, 0) ∈ S) :
    IsClosed {q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) |
      1 < ‖q.1.val‖ ∧ C (bud q.1.val) = q.2.val} := by
  let V : Set (Metric.ball (0 : cZ) 2 × ↥(Sᶜ)) :=
    {q | 1 ≤ ‖q.1.val‖}
  have hv : Qf (fun q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hV : IsClosed V := isClosed_le continuous_const (continuous_norm.comp hv)
  have hnzero : Set.MapsTo (fun q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) => q.1.val)
      V ({0}ᶜ : Set cZ) := by
    intro q hq
    change q.1.val ≠ 0
    apply norm_pos_iff.mp
    exact zero_lt_one.trans_le hq
  have jU : Qh
      (fun q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) => bud q.1.val) V :=
    mzU.continuousOn.comp hv.continuousOn hnzero
  have hdomain : Set.MapsTo
      (fun q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) => bud q.1.val)
      V (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    intro q hq
    have j4 : ‖q.1.val‖ < 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using q.1.property
    refine ⟨Set.mem_univ _, ?_, ?_⟩ <;> change _ < _ <;> dsimp [bud]
    · linarith [show 1 ≤ ‖q.1.val‖ from hq]
    · linarith
  have hclosed : IsClosed {q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) |
      q ∈ V ∧ C (bud q.1.val) = q.2.val} :=
    hV.isClosed_eq (hC.comp jU hdomain)
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have heq : {q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) |
      q ∈ V ∧ C (bud q.1.val) = q.2.val} =
      {q : Metric.ball (0 : cZ) 2 × ↥(Sᶜ) |
        1 < ‖q.1.val‖ ∧ C (bud q.1.val) = q.2.val} := by
    ext q
    constructor
    · rintro ⟨hq, heq⟩
      refine ⟨lt_of_le_of_ne hq ?_, heq⟩
      intro hnorm
      have hzero : bud q.1.val = (aAq q.1.val, 0) := by
        simp [bud, ← hnorm]
      rw [hzero] at heq
      exact q.2.property (heq ▸ agO (aAq q.1.val))
    · exact fun h => ⟨h.1.le, h.2⟩
  rwa [← heq]
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
theorem qJe {r : ℝ} (hr : 0 < r) (c : ℝ)
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r)
    (z : aZ) :
    cUW F T hT i r c (z, 0) ∈ (F.event T hT).acu := by
  apply (F.event T hT).bq8.isClosed.frontier_subset
  rw [(F.event T hT).bm0]
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [← qJ1 F T hT i hr c hball]
  exact Set.mem_image_of_mem _ ⟨Set.mem_univ _, Set.mem_singleton _⟩
theorem aahs {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (hdom : {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5) ∩
        ((F.event T hT).ah7 i).at6 ⁻¹'
          (((F.event T hT).ah7 i).collapse ''
            ((F.event T hT).vP i).b9.region
              (-((F.event T hT).vP i).b9.epsilon⁻¹) 1))
    (hball : F.n5.metric.ball 0
      (F.n5.s9.radius + 4) = Metric.ball 0 r) :
    IsClosed {q : Metric.ball (0 : cZ) 2 × ↥((F.event T hT).acuᶜ) |
      1 < ‖q.1.val‖ ∧ cUW F T hT i r c (bud q.1.val) = q.2.val} :=
  qFW _ (fr5 F T hT i hc hcr hdom).continuousOn
    (qJe F T hT i (hc.trans hcr) c hball)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
theorem aaj8 {R : ℝ} (hR : 0 < R) :
    ∃ e : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      StrictMono e ∧ e 0 < 0 ∧ -R < e 0 ∧
      ∀ s : ℝ, R ≤ |s| → e s = s := by
  let L : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toFun := fun s => s / R + 1 / 16
    invFun := fun s => R * (s - 1 / 16)
    left_inv := by
      intro s
      dsimp
      field_simp
      ring
    right_inv := by
      intro s
      dsimp
      field_simp
      ring
    contMDiff_toFun := ((contDiff_id.div_const R).add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff }
  let l := efD (1 / 4) (by norm_num) (by norm_num)
  let D : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toEquiv := l.toEquiv
    contMDiff_toFun := (fr1 (1 / 4)).contMDiff
    contMDiff_invFun := (iKr (by norm_num : 0 < (1 : ℝ) / 4)
      (by norm_num)).contMDiff }
  let e := (L.trans D).trans L.symm
  have oA (s : ℝ) : e s =
      R * (bYt (1 / 4) (s / R + 1 / 16) - 1 / 16) := rfl
  have he0 : e 0 = -(11 / 240) * R := by
    rw [oA]
    simp only [zero_div, zero_add]
    rw [gPD (1 / 4) (by norm_num : |(1 : ℝ) / 16| ≤ 1 / 8)]
    ring
  refine ⟨e, ?_, by rw [he0]; linarith, by rw [he0]; linarith, ?_⟩
  · intro s t hst
    rw [oA, oA]
    apply mul_lt_mul_of_pos_left _ hR
    apply sub_lt_sub_right
    exact mzt (by norm_num) (by norm_num)
      (by linarith [div_lt_div_of_pos_right hst hR])
  · intro s hs
    have hout : 1 / 4 ≤ |s / R + 1 / 16| := by
      by_contra h
      have hh := abs_lt.mp (lt_of_not_ge h)
      have hlo : -R < s := by
        simpa using (lt_div_iff₀ hR).mp (by linarith : -1 < s / R)
      have hhi : s < R := by
        simpa using (div_lt_iff₀ hR).mp (by linarith : s / R < 1)
      exact (not_lt_of_ge hs) (abs_lt.mpr ⟨hlo, hhi⟩)
    rw [oA, eAY (1 / 4) hout]
    field_simp
    ring
theorem aad7
    {Q : Type*} [Qe Q] [Qj cZ Q] [T2Space Q]
    (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 Q ∞)
    {δ R : ℝ} (hR : 0 < R) (hRδ : R < δ)
    (hc : c.source = univ ×ˢ Ioo (-δ) δ) :
    ∃ (e : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞)
      (H : Qi (𝓡 3) (𝓡 3) Q Q ∞),
      StrictMono e ∧ e 0 < 0 ∧ -R < e 0 ∧
      (∀ s : ℝ, R ≤ |s| → e s = s) ∧
      (∀ (z : aZ) (s : ℝ), s ∈ Ioo (-δ) δ →
        H (c (z, s)) = c (z, e s)) ∧
      ∀ x : Q, x ∉ c '' (univ ×ˢ Icc (-R) R) → H x = x := by
  obtain ⟨e, he, he0, heR, hfix⟩ := aaj8 hR
  obtain ⟨H, hH, auH⟩ := aaj9 c hRδ hc e hfix
  exact ⟨e, H, he, he0, heR, hfix, hH, auH⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] gQa ka2 gQb
  f5e iLm
def iLu (p : akp) :
    TopologicalSpace.Opens aTR.{u}.carrier :=
  ⟨({ULift.up p} : Set aTR.{u}.carrier)ᶜ, isClosed_singleton.isOpen_compl⟩
noncomputable def aaer (p : akp) :
    iLu.{u} p := by
  let q := (mBd p).nonempty.choose
  have hq : q ≠ p := (mBd p).nonempty.choose_spec
  refine ⟨ULift.up q, ?_⟩
  intro heq
  exact hq (congrArg ULift.down heq)
noncomputable def aaes (p : akp) :
    (iLu.{u} p) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (eBf p) where
  toFun := fun x => ⟨x.val.down, fun h => x.property (ULift.ext _ _ h)⟩
  invFun := fun x => ⟨ULift.up x.val, fun h => x.property (congrArg ULift.down h)⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (eBf p) _).mp
    exact qIj.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (iLu p) _).mp
    exact qIk.comp contMDiff_subtype_val
variable (A : l5.{u}) {p : akp} {U : Set A.carrier}
noncomputable def aaet
    (C : ata A.carrier p U) :
    (iLu.{u} p) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (eZP C) :=
  (aaes p).trans (aaeu C)
noncomputable def dXf
    (C : ata A.carrier p U) :
    ak4 aTR.{u} A
      ({ULift.up p} : Set aTR.{u}.carrier)ᶜ U :=
  kay (iLu p) (eZP C)
    (aaet A C) (aaer p)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M38
theorem aadz
    (N : aKf.{u}) (F : kW.{u}) (t : ℝ)
    (x : (F.slice t).carrier) (hx : Qg (connectedComponent x))
    (adh : ∀ y ∈ connectedComponent x,
      ajR F t y F.parameters.epsilon F.parameters.C)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    Nonempty (aYj (av7 (F.slice t) x)) ∨
    Nonempty (a4J (av7 (F.slice t) x)) ∨
    Nonempty (aDp .cmQ
      (connectedComponent x)) := by
  rcases aadA N F t x hx adh hepsilon with
    ⟨kind, ⟨C⟩⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · cases kind with
    | bFK =>
      exact Or.inr (Or.inl ⟨aabA (F.slice t) x C⟩)
    | boG =>
      exact Or.inr (Or.inl ⟨qG7 (F.slice t) x C⟩)
    | cmQ =>
      exact Or.inr (Or.inr ⟨C⟩)
  · exact Or.inl ⟨qHW (F.slice t) Q x hQ⟩
  · exact Or.inr (Or.inl ⟨qGi (F.slice t) Q x hQ⟩)
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem z4f :
    z4g.{u} := by
  intro M _ _ _ _ _ _ _ _ N I
  exact ⟨z4h I⟩
end PoincareMT
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
namespace aeO.aqm
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
theorem adMr (i : Bool × Bool) :
    (B.face i).carrier \ interior (⋃ j, (B.face j).carrier) ⊆
      ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  rintro q ⟨hq, hnot⟩
  have cW : q ∈ frontier (B.face i).carrier :=
    ⟨subset_closure hq, fun h => hnot (interior_mono (subset_iUnion _ i) h)⟩
  rw [(B.face i).bLg] at cW
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp cW
  fin_cases k
  · exact ⟨t, ht, rfl⟩
  · by_cases hzero : t = 0
    · subst t
      have heq : ((B.face i).boundary 1).map 0 = p := by
        rw [B.dkV i 0 (by simp)]
        simpa [Prod.zero_eq_mk] using P.c8m i
      exact False.elim (hnot (heq.symm ▸ B.ho8))
    by_cases hone : t = 1
    · subst t
      refine ⟨1, by simp, ?_⟩
      change ((B.face i).boundary 0).map 1 = ((B.face i).boundary 1).map 1
      rw [B.amf i 0, B.amf i 1]
      simp [adz, Fin.succAbove]
    exact False.elim (hnot (B.r3e i
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩))
  · by_cases hzero : t = 0
    · subst t
      have heq : ((B.face i).boundary 2).map 0 = p := by
        rw [B.c8l i 0 (by simp)]
        simpa [Prod.zero_eq_mk] using P.c8m i
      exact False.elim (hnot (heq.symm ▸ B.ho8))
    by_cases hone : t = 1
    · subst t
      refine ⟨0, by simp, ?_⟩
      change ((B.face i).boundary 0).map 0 = ((B.face i).boundary 2).map 1
      rw [B.amf i 0, B.amf i 2]
      simp [adz, Fin.succAbove, Fin.lt_def]
    exact False.elim (hnot (B.r3f i
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩))
omit [T2Space M] in
theorem jlP (i : Bool × Bool) :
    affineSegment ℝ
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (B.scale, 0)))
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, B.scale))) ⊆
        (chartAt (Qd ℝ (Fin 2)) (x i)).target := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  rintro z ⟨t, ht, rfl⟩
  have hsource : ((1 - t) * B.scale, t * B.scale) ∈ (B.aC0 i).source := by
    apply B.crE i
    exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) B.iO.le,
      mul_nonneg ht.1 B.iO.le, by nlinarith⟩
  have h := B.fbt i ((B.aC0 i).map_source hsource)
  rw [B.fbs i t, B.dyp i B.scale (by simp [B.iO.le]),
    B.dyq i B.scale (by simp [B.iO.le])] at h
  simpa only [AffineMap.lineMap_apply_module] using h
omit [T2Space M] in
theorem adMs (i : Bool × Bool) :
    chartAt (Qd ℝ (Fin 2)) (x i) ''
      (((B.face i).boundary 0).map '' Icc (0 : ℝ) 1) =
    affineSegment ℝ
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (B.scale, 0)))
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, B.scale))) := by
  rw [B.gpu i]
  apply subset_antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [(chartAt (EuclideanSpace ℝ (Fin 2)) (x i)).right_inv
      (B.jlP i hz)] using hz
  · intro z hz
    exact ⟨_, ⟨z, hz, rfl⟩, (chartAt (Qd ℝ (Fin 2)) (x i)).right_inv
      (B.jlP i hz)⟩
omit [T2Space M] in
theorem jk0 (i : Bool × Bool) :
    chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (B.scale, 0)) ≠
      chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, B.scale)) := by
  intro h
  have fO : (B.scale, 0) ∈ (B.aC0 i).source :=
    B.crE i ⟨B.iO.le, le_rfl, by simp⟩
  have kJ : (0, B.scale) ∈ (B.aC0 i).source :=
    B.crE i ⟨le_rfl, B.iO.le, by simp⟩
  have heq : B.aC0 i (B.scale, 0) = B.aC0 i (0, B.scale) := by
    rw [B.dyp i B.scale (by simp [B.iO.le]),
      B.dyq i B.scale (by simp [B.iO.le])]
    exact h
  exact B.iO.ne' (congrArg Prod.fst ((B.aC0 i).injOn fO kJ heq))
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (B : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
theorem adMt
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (R : D.regions) (p : D.vertices) (i : Bool × Bool) :
    frontier (D.aYG B region R) ∩ ((B p).face i).carrier ⊆
      acU D.centers D.radius ∪
        (((B p).face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  have aeG := D.r3g
    (fun a : D.vertices × (Bool × Bool) => region a.1 a.2)
    (fun a => ((B a.1).face a.2).carrier)
    (fun a => ((B a.1).face a.2).aoL) (fun a => wD a.1 a.2) R
  rintro q ⟨hq, hcap⟩
  by_cases hK : q ∈ acU D.centers D.radius
  · exact Or.inl hK
  have ajC := (aeG hq).resolve_left hK
  refine Or.inr ((B p).adMr i ⟨hcap, ?_⟩)
  intro hlocal
  apply ajC.2
  exact interior_mono (iUnion_subset (fun j => subset_iUnion
    (fun a : D.vertices × (Bool × Bool) => ((B a.1).face a.2).carrier) (p, j))) hlocal
theorem adMu
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    {R : D.regions} {p : D.vertices} {i : Bool × Bool} (hassign : region p i = R)
    {A : Set M} (hA : Disjoint A (interior (D.aYG B region R)))
    (hK : Disjoint A (acU D.centers D.radius)) :
    A ∩ ((B p).face i).carrier ⊆ (((B p).face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  rintro q ⟨hqA, hcap⟩
  have aeG : q ∈ D.aYG B region R :=
    mem_iUnion.mpr ⟨⟨(p, i), hassign⟩, hcap⟩
  have cW : q ∈ frontier (D.aYG B region R) :=
    ⟨subset_closure aeG, fun h => disjoint_left.mp hA hqA h⟩
  exact (D.adMt B region wD R p i
    ⟨cW, hcap⟩).resolve_left (fun h => disjoint_left.mp hK hqA h)
theorem adMv
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    {R : D.regions} {p : D.vertices} {i : Bool × Bool} (hassign : region p i = R)
    {A C : Set M} (hC : D.aYG B region R ⊆ C)
    (hA : Disjoint A (interior C))
    (hK : Disjoint A (acU D.centers D.radius)) :
    A ∩ ((B p).face i).carrier ⊆ (((B p).face i).boundary 0).map '' Icc (0 : ℝ) 1 :=
  D.adMu B region wD hassign
    (hA.mono_right (interior_mono hC)) hK
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qd ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qd ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
def eoO (R : D.regions) : Set M :=
  ⋃ a : {a : D.aGD chart cut S // a.1.1.1 = R},
    (B a.1.1 a.1.2).faces.carrier
omit [T2Space M] in
theorem adPF (R : D.regions) :
    D.eoO chart cut S K B R =
      ⋃ p : {p : D.aoB // p.1.1 = R}, ⋃ i, (B p.1 i).faces.carrier := by
  ext q
  constructor
  · rintro hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨a.1.1, a.2⟩, mem_iUnion.mpr ⟨a.1.2, ha⟩⟩
  · intro hq
    obtain ⟨p, hp⟩ := mem_iUnion.mp hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨⟨p.1, i⟩, p.2⟩, hi⟩
omit [T2Space M] in
theorem adPG (R : D.regions) :
    Qg (D.eoO chart cut S K B R) :=
  isCompact_iUnion (fun a => isCompact_iUnion
    (fun i => ((B a.1.1 a.1.2).faces.face i).gvA))
theorem adPH (R : D.regions) :
    closure (interior (D.eoO chart cut S K B R)) =
      D.eoO chart cut S K B R :=
  Poincare.Topology.fF7 _
    (fun a => (B a.1.1 a.1.2).faces.aoL)
    (fun a => (B a.1.1 a.1.2).faces.cPj)
omit [T2Space M] in
theorem adPI
    (wD : ∀ p i, (B p i).faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ p.1.1)) (R : D.regions) :
    D.eoO chart cut S K B R ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) := by
  apply iUnion_subset
  intro a
  simpa only [a.2] using wD a.1.1 a.1.2
variable {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
def aZu (R : D.regions) : Set M :=
  D.aYG caps region R ∪ D.eoO chart cut S K B R
omit [T2Space M] in
theorem nw0 (R : D.regions) :
    Qg (D.aZu chart cut S K B caps region R) :=
  (D.jlM caps region R).union
    (D.adPG chart cut S K B R)
theorem adPJ (R : D.regions) :
    closure (interior (D.aZu chart cut S K B caps region R)) =
      D.aZu chart cut S K B caps region R := by
  apply subset_antisymm
    (closure_minimal interior_subset (D.nw0 chart cut S K B caps region R).isClosed)
  apply union_subset
  · rw [← D.adPK caps region R]
    exact closure_mono (interior_mono subset_union_left)
  · rw [← D.adPH chart cut S K B R]
    exact closure_mono (interior_mono subset_union_right)
omit [T2Space M] in
theorem r1X
    (aQl : ∀ p i, (B p i).faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ p.1.1))
    (adJ : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))) (R : D.regions) :
    D.aZu chart cut S K B caps region R ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) :=
  union_subset (D.r4L caps region adJ R)
    (D.adPI chart cut S K B aQl R)
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
structure aNz
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s)))
    (e : D.ajr) (R : D.regions) {a b : ℝ}
    (g : D.aE6 e R (chartAt (Qd ℝ (Fin 2)) (chart R)).symm a b)
    (terminal : Bool) (trim : ℝ) where
  ab0 : Bool × Bool
  aZt : Fin 3
  eJO : aZt = 1 ∨ aZt = 2
  ab0_region : region (D.afi e terminal) ab0 = R
  mPj : (if terminal then b else a) = (if terminal then 1 - trim else trim)
  jlb :
    (((B (D.afi e terminal)).face ab0).boundary aZt).map '' Icc (0 : ℝ) 1 =
      D.ahk e terminal '' Icc 0 trim
  adPb : (((B (D.afi e terminal)).face ab0).boundary aZt).map 0 =
    (D.afi e terminal : M)
  eoM : (((B (D.afi e terminal)).face ab0).boundary aZt).map 1 =
    D.ahk e terminal trim
  direction : Qd ℝ (Fin 2)
  direction_eq : direction = (B (D.afi e terminal)).bsH ab0 (decide (aZt = 1))
  fF0 : direction ≠ 0
  gpf : (B (D.afi e terminal)).bzZ ab0 (decide (aZt = 1)) =
    chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim)
  transverse : 0 < (g.frame direction).2 -
    deriv g.lower (g.parameter (if terminal then 1 - trim else trim)) * (g.frame direction).1
  normal : (ℝ × ℝ) →L[ℝ] ℝ
  nxY : normal (g.frame direction) = 0
  nxZ : if terminal then
      normal (1, deriv g.lower (g.parameter (1 - trim))) < 0
    else 0 < normal (1, deriv g.lower (g.parameter trim))
  neighborhood : Set (ℝ × ℝ)
  a5x : IsOpen neighborhood
  nxX :
    (g.parameter (if terminal then 1 - trim else trim),
      g.lower (g.parameter (if terminal then 1 - trim else trim))) ∈ neighborhood
  nx0 : ∀ q ∈ D.cjP region chart B R g.frame ∩ neighborhood,
    normal (q - (g.parameter (if terminal then 1 - trim else trim),
      g.lower (g.parameter (if terminal then 1 - trim else trim)))) ≤ 0
  length : ℝ
  nwV : length ∈ Ioo (0 : ℝ) 1
  ckL : ∀ u : ℝ,
    (chartAt (Qd ℝ (Fin 2)) (chart R)).symm
      (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) + u • direction) =
        (((B (D.afi e terminal)).face ab0).boundary 0).map
          (if aZt = 1 then 1 - u else u)
  gpu :
    (fun u : ℝ => (chartAt (Qd ℝ (Fin 2)) (chart R)).symm
      (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) + u • direction)) ''
        Icc (0 : ℝ) 1 = (((B (D.afi e terminal)).face ab0).boundary 0).map '' Icc (0 : ℝ) 1
  adPc : ∀ u ∈ Icc (0 : ℝ) length,
    chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) + u • direction ∈
        (chartAt (Qd ℝ (Fin 2)) (chart R)).target ∧
    (g.frame (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
      u • direction)).1 ∈ Ioo g.d1t g.d1u ∧
    |(g.frame (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
      u • direction)).2 - g.lower
        (g.frame (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
          u • direction)).1| < g.fAn ∧
    (0 < u → (chartAt (Qd ℝ (Fin 2)) (chart R)).symm
      (chartAt (Qd ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) + u • direction) ∈
        connectedComponentIn (acU D.centers D.radius)ᶜ R)
section Construction
variable
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s)))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (e : D.ajr) (R : D.regions) (hR : R = D.biG e ∨ R = D.biH e)
include hdisjoint aus hclosed hR
theorem r4q {a b : ℝ} (hab : a ≤ b)
    (g : D.aE6 e R (chartAt (Qd ℝ (Fin 2)) (chart R)).symm a b)
    (terminal : Bool) (trim : ℝ)
    (ao4 : (if terminal then b else a) = (if terminal then 1 - trim else trim))
    (hmatch : trim ∈ Ioo (0 : ℝ) (1 / 3) ∧
      ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
        (((B (D.afi e terminal)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
          D.ahk e terminal '' Icc 0 trim ∧
        (((B (D.afi e terminal)).face j).boundary k).map '' Icc (0 : ℝ) 1 =
          D.ahk e terminal '' Icc 0 trim ∧
        ∀ s, s = i ∨ s = j →
          (((B (D.afi e terminal)).face s).boundary k).map 0 =
            (D.afi e terminal : M) ∧
          (((B (D.afi e terminal)).face s).boundary k).map 1 =
            D.ahk e terminal trim ∧
          ∃ J : Qb ℝ ℝ,
            J (B (D.afi e terminal)).scale = trim ∧
            Icc 0 (B (D.afi e terminal)).scale ⊆ J.source ∧
            StrictMonoOn J J.source ∧ ContDiffOn ℝ ∞ J J.source ∧
            ContDiffOn ℝ ∞ J.symm J.target ∧
            ∀ u ∈ Icc 0 (B (D.afi e terminal)).scale,
              D.ahk e terminal (J u) =
                (P (D.afi e terminal)).aBb s
                  (if k = 1 then (0, u) else (u, 0))) :
    Nonempty (D.aNz P region chart B e R g terminal trim) := by
  obtain ⟨aIF, i, j, k, hij, hk, hi, hj, biy⟩ := hmatch
  have htI : (if terminal then 1 - trim else trim) ∈ Icc a b := by
    rw [← ao4]
    cases terminal
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
  have htG := g.bEW htI
  have ajU : g.parameter (if terminal then 1 - trim else trim) ∈ Ioo g.d1t g.d1u := by
    rw [← ao4]
    cases terminal
    · exact (g.nxR hab).1
    · exact (g.nxR hab).2
  have adPd (s : Bool × Bool) (hs : s = i ∨ s = j) :
      ∃ J : Qb ℝ ℝ,
        J (B (D.afi e terminal)).scale = trim ∧
        Icc 0 (B (D.afi e terminal)).scale ⊆ J.source ∧
        StrictMonoOn J J.source ∧ ContDiffOn ℝ ∞ J J.source ∧
        ∀ u ∈ Icc 0 (B (D.afi e terminal)).scale,
          D.ahk e terminal (J u) =
            (P (D.afi e terminal)).aBb s
              (if k = 1 then (0, u) else (u, 0)) := by
    obtain ⟨J, hJ, hsrc, hmono, hsm, _, aak⟩ := (biy s hs).2.2
    exact ⟨J, hJ, hsrc, hmono, hsm, aak⟩
  obtain ⟨s, d, ℓ, W, ρ, hs, hsR, hd, b5n, hbase, adx, hnormal, hsign,
    hW, hmem, hsep, hρ, ahd, himage, uj⟩ :=
    D.adPe P region chart B hdisjoint aus hclosed
      (D.afi e terminal) e terminal ⟨aIF.1, aIF.2.trans (by norm_num)⟩ hij k hk
      (fun s hs => (biy s hs).2.1) adPd R hR
      g.frame g.parameter g.jlc g.a9X g.ghJ g.cYV
      htG (g.r4b _ htI) ajU g.iG_width_pos
      (fun y hy z hz => (g.iG y hy z hz).2.2.1)
  refine ⟨{
    ab0 := s
    aZt := k
    eJO := hk
    ab0_region := hsR
    mPj := ao4
    jlb := ?_
    adPb := (biy s hs).1
    eoM := (biy s hs).2.1
    direction := d
    direction_eq := hd
    fF0 := b5n
    gpf := hbase
    transverse := adx
    normal := ℓ
    nxY := hnormal
    nxZ := ?_
    neighborhood := W
    a5x := hW
    nxX := hmem
    nx0 := hsep
    length := ρ
    nwV := hρ
    ckL := ahd
    gpu := himage
    adPc := uj }⟩
  · rcases hs with rfl | rfl
    · exact hi
    · exact hj
  · cases terminal <;> exact hsign
section Subdivision
variable (cut : Bool → ℝ)
    (hmatch : ∀ terminal : Bool, cut terminal ∈ Ioo (0 : ℝ) (1 / 3) ∧
      ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
        (((B (D.afi e terminal)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
          D.ahk e terminal '' Icc 0 (cut terminal) ∧
        (((B (D.afi e terminal)).face j).boundary k).map '' Icc (0 : ℝ) 1 =
          D.ahk e terminal '' Icc 0 (cut terminal) ∧
        ∀ s, s = i ∨ s = j →
          (((B (D.afi e terminal)).face s).boundary k).map 0 =
            (D.afi e terminal : M) ∧
          (((B (D.afi e terminal)).face s).boundary k).map 1 =
            D.ahk e terminal (cut terminal) ∧
          ∃ J : Qb ℝ ℝ,
            J (B (D.afi e terminal)).scale = cut terminal ∧
            Icc 0 (B (D.afi e terminal)).scale ⊆ J.source ∧
            StrictMonoOn J J.source ∧ ContDiffOn ℝ ∞ J J.source ∧
            ContDiffOn ℝ ∞ J.symm J.target ∧
            ∀ u ∈ Icc 0 (B (D.afi e terminal)).scale,
              D.ahk e terminal (J u) =
                (P (D.afi e terminal)).aBb s
                  (if k = 1 then (0, u) else (u, 0)))
    (S : D.aGE e R
      (chartAt (Qd ℝ (Fin 2)) (chart R)).symm (cut false) (1 - cut true))
include hmatch
theorem adPf :
    Nonempty
      (D.aNz P region chart B e R (S.piece S.asn) false (cut false) ×
        D.aNz P region chart B e R (S.piece S.asR) true (cut true)) := by
  obtain ⟨L⟩ := D.r4q P region chart B hdisjoint aus hclosed e R hR
    (S.aAR S.asn).le (S.piece S.asn) false (cut false)
    (by simpa only [Bool.false_eq_true, ite_false, S.ceY] using S.aJ7)
    (hmatch false)
  obtain ⟨R⟩ := D.r4q P region chart B hdisjoint aus hclosed e R hR
    (S.aAR S.asR).le (S.piece S.asR) true (cut true)
    (by simpa only [ite_true, S.b9r] using S.aId) (hmatch true)
  exact ⟨L, R⟩
theorem adJp :
    ∃ (L : D.aNz P region chart B e R (S.piece S.asn) false (cut false))
      (T : D.aNz P region chart B e R (S.piece S.asR) true (cut true)),
      Nonempty (S.aPD L.direction T.direction) := by
  obtain ⟨L, T⟩ := D.adPf P region chart B hdisjoint aus hclosed
    e R hR cut hmatch S
  exact ⟨L, T, S.adOG (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    L.direction T.direction L.transverse T.transverse⟩
end Subdivision
end Construction
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO.aqm
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
noncomputable def i8W (K : Set M) (i : Bool × Bool) (ρ : ℝ) : Set ℝ := by
  classical
  exact Icc (if ((B.face i).boundary 0).map 0 ∈ K then ρ else 0)
    (if ((B.face i).boundary 0).map 1 ∈ K then 1 - ρ else 1)
def g2I (K : Set M) (i : Bool × Bool) (ρ : ℝ) : Set M :=
  ((B.face i).boundary 0).map '' B.i8W K i ρ
noncomputable def e64 (K : Set M) (i : Bool × Bool)
    (terminal : Bool) (ρ : ℝ) : Set M := by
  classical
  exact if ((B.face i).boundary 0).map (if terminal then 1 else 0) ∈ K then
    ((B.face i).boundary 0).map '' (if terminal then Ioo (1 - ρ) 1 else Ioo 0 ρ)
  else ∅
omit [T2Space M] in
theorem adOM (K : Set M) (i : Bool × Bool)
    (terminal : Bool) (ρ : ℝ)
    (aph : ((B.face i).boundary 0).map (if terminal then 1 else 0) ∈ K) :
    B.e64 K i terminal ρ =
      (fun t : ℝ => (chartAt (Qd ℝ (Fin 2)) (x i)).symm
        (B.bzZ i terminal + t • B.bsH i terminal)) '' Ioo 0 ρ := by
  classical
  rw [e64, if_pos aph]
  cases terminal
  · symm
    apply image_congr
    intro t ht
    exact B.eJV i false t
  · ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simpa using B.eJV i true (1 - t)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      exact (B.eJV i true t).symm
omit [T2Space M] in
theorem nya (K : Set M) (i : Bool × Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    B.i8W K i ρ ⊆ Icc (0 : ℝ) 1 := by
  classical
  intro t ht
  simp only [i8W, mem_Icc] at ht
  split_ifs at ht <;> constructor <;> linarith [ht.1, ht.2]
omit [T2Space M] in
theorem adQp (K : Set M) (i : Bool × Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Qg (B.g2I K i ρ) :=
  isCompact_Icc.image_of_continuousOn
    (((B.face i).boundary 0).smooth.continuousOn.mono (B.nya K i hρ))
omit [T2Space M] in
theorem r4R (K : Set M) (i : Bool × Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    B.g2I K i ρ ⊆ ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 :=
  image_mono (B.nya K i hρ)
theorem adQq (K : Set M) (i : Bool × Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    B.g2I K i ρ ⊆ (B.face i).carrier :=
  (B.r4R K i hρ).trans
    (((B.face i).aPE 0).trans (B.face i).aoL.frontier_subset)
omit [T2Space M] in
theorem r4H (i : Bool × Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face i).boundary 0).map t ∈ P.ab0 i := by
  have h := B.nyb i false ht
  rwa [B.eJV, if_neg Bool.false_ne_true] at h
omit [T2Space M] in
theorem adQr (K : Set M)
    (hlocal : ∀ q ∈ P.carrier, q ∈ K ↔ q ∈ P.circles)
    (i : Bool × Bool) {ρ : ℝ} (hρ : 0 < ρ) : Disjoint (B.g2I K i ρ) K := by
  classical
  apply disjoint_left.mpr
  rintro q ⟨t, ht, rfl⟩ hK
  have bCe := B.nya K i hρ.le ht
  by_cases ht0 : t = 0
  · subst t
    have hbound := ht.1
    simp only [if_pos hK] at hbound
    linarith
  by_cases ht1 : t = 1
  · subst t
    have hbound := ht.2
    simp only [if_pos hK] at hbound
    linarith
  have aus := B.r4H i
    ⟨lt_of_le_of_ne bCe.1 (Ne.symm ht0), lt_of_le_of_ne bCe.2 ht1⟩
  exact disjoint_left.mp (P.kzW i) aus
    ((hlocal _ (P.i8D i (P.kzV i aus))).mp hK)
omit [T2Space M] in
theorem adP4 (K : Set M) (i : Bool × Bool) (ρ : ℝ) :
    ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 ⊆
      K ∪ B.g2I K i ρ ∪
        (B.e64 K i false ρ ∪ B.e64 K i true ρ) := by
  classical
  rintro q ⟨t, ht, rfl⟩
  by_cases hK : ((B.face i).boundary 0).map t ∈ K
  · exact Or.inl (Or.inl hK)
  by_cases awd : t ∈ B.i8W K i ρ
  · exact Or.inl (Or.inr ⟨t, awd, rfl⟩)
  have h0 : ((B.face i).boundary 0).map 0 ∈ K → 0 < t := by
    intro h
    exact lt_of_le_of_ne ht.1 (fun he => hK (he ▸ h))
  have h1 : ((B.face i).boundary 0).map 1 ∈ K → t < 1 := by
    intro h
    exact lt_of_le_of_ne ht.2 (fun he => hK (he.symm ▸ h))
  simp only [i8W, mem_Icc, not_and_or, not_le] at awd
  rcases awd with hleft | hright
  · by_cases hstart : ((B.face i).boundary 0).map 0 ∈ K
    · simp only [if_pos hstart] at hleft
      apply Or.inr ∘ Or.inl
      simp only [e64, Bool.false_eq_true, ite_false, if_pos hstart]
      exact ⟨t, ⟨h0 hstart, hleft⟩, rfl⟩
    · simp only [if_neg hstart] at hleft
      exact False.elim (not_lt_of_ge ht.1 hleft)
  · by_cases j6 : ((B.face i).boundary 0).map 1 ∈ K
    · simp only [if_pos j6] at hright
      apply Or.inr ∘ Or.inr
      simp only [e64, ite_true, if_pos j6]
      exact ⟨t, ⟨hright, h1 j6⟩, rfl⟩
    · simp only [if_neg j6] at hright
      exact False.elim (not_lt_of_ge ht.2 hright)
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qj (Qd ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (B : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
def i8V (R : D.regions) (ρ : ℝ) : Set M :=
  ⋃ a : {a : D.vertices × (Bool × Bool) // region a.1 a.2 = R},
    (B a.1.1).g2I (acU D.centers D.radius) a.1.2 ρ
omit [T2Space M] in
theorem adP7 (R : D.regions) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Qg (D.i8V B region R ρ) :=
  isCompact_iUnion (fun a => (B a.1.1).adQp _ a.1.2 hρ)
omit [T2Space M] in
theorem adQs
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (R : D.regions) {ρ : ℝ} (hρ : 0 < ρ) :
    Disjoint (D.i8V B region R ρ) (acU D.centers D.radius) := by
  apply disjoint_left.mpr
  intro q hq hK
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  exact disjoint_left.mp ((B a.1.1).adQr _ (hlocal a.1.1) a.1.2 hρ) ha hK
theorem adP9
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (wD : ∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (R : D.regions) {ρ : ℝ} (hρ : 0 < ρ) :
    D.i8V B region R ρ ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ R := by
  intro q hq
  have hnot := disjoint_left.mp (D.adQs B region hlocal R hρ) hq
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  apply D.d4r R
  refine ⟨?_, hnot⟩
  rw [← a.property]
  exact wD _ _ ((B a.1.1).adQq _ a.1.2 hρ.le ha)
end afO
end PoincareMT.Topology.Surface
end
