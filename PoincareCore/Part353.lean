/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part346
import PoincareCore.Part345
local notation:max "Qa" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
open Plane.deX.deY
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem de2 {y : E3} {z : Real} (hy : y 2 = z) :
    Saddle.toE3 (Saddle.toE2 y) z = y := by
  ext i
  fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hy]
private theorem fqZ (x : E2) (z : Real) :
    Saddle.toE2 (Saddle.toE3 x z) = x := by
  ext i
  fin_cases i <;> rfl
private theorem c8A : ContDiff Real ∞ Saddle.toE2 := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
private theorem ezK (z : Real) : ContDiff Real ∞ (fun x : E2 => Saddle.toE3 x z) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  · exact contDiff_const
private def ezL (G : Qa (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hG : ∀ y, G y 2 = y 2) (z : Real) :
    Qa (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := Saddle.toE2 (G (Saddle.toE3 x z))
  invFun x := Saddle.toE2 (G.symm (Saddle.toE3 x z))
  left_inv x := by
    change Saddle.toE2 (G.symm (Saddle.toE3 (Saddle.toE2 (G (Saddle.toE3 x z))) z)) = x
    have hg : G (Saddle.toE3 x z) 2 = z := hG _
    rw [de2 hg, G.symm_apply_apply, fqZ]
  right_inv x := by
    change Saddle.toE2 (G (Saddle.toE3 (Saddle.toE2 (G.symm (Saddle.toE3 x z))) z)) = x
    have hGi : G.symm (Saddle.toE3 x z) 2 = z := by
      have hh := (hG (G.symm (Saddle.toE3 x z))).symm
      rw [G.apply_symm_apply] at hh
      exact hh
    rw [de2 hGi, G.apply_symm_apply, fqZ]
  contMDiff_toFun := (c8A.comp (G.contDiff.comp (ezK z))).contMDiff
  contMDiff_invFun := (c8A.comp (G.symm.contDiff.comp (ezK z))).contMDiff
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem cDg (d : alJ M P p e) (y : E3) :
    d.flatten y 2 = inner Real (M.v : E3) y :=
  (d.bjF (d.D y)).trans (d.brz y)
private def iHA (d₁ d₂ : alJ M P p e) :
    Qa (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  (d₁.transport.trans d₁.flatten).symm.trans (d₂.transport.trans d₂.flatten)
private theorem zzO
    (d₁ d₂ : alJ M P p e)
    (oq : d₂.model = d₁.model) (jg : d₂.scale = d₁.scale)
    (lC : d₂.ap8 = bYh d₁.ap8) :
    ∀ y, iHA d₁ d₂ y 2 = y 2 := by
  have hcenter : d₂.model (d₂.ap8 0) = d₁.model (d₁.ap8 0) := by
    rw [oq, lC, iHB]
  intro y
  let H₁ := d₁.transport.trans d₁.flatten
  have hh := cDg d₁ (d₁.transport (H₁.symm y))
  rw [d₁.bUz] at hh
  change H₁ (H₁.symm y) 2 = _ at hh
  rw [H₁.apply_symm_apply] at hh
  change d₂.flatten (d₂.transport (H₁.symm y)) 2 = y 2
  rw [cDg, d₂.bUz, jg, hcenter]
  exact hh.symm
private theorem zzP
    (d₁ d₂ : alJ M P p e) (oq : d₂.model = d₁.model) :
    iHA d₁ d₂ '' (d₁.flatten '' (d₁.aa7 '' sphere (0 : E3) 1)) =
      d₂.flatten '' (d₂.aa7 '' sphere (0 : E3) 1) := by
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨d₂.aa7 x, ⟨x, hx, rfl⟩, ?_⟩
    change d₂.flatten (d₂.transport (d₂.model x)) =
      (d₂.transport.trans d₂.flatten)
        ((d₁.transport.trans d₁.flatten).symm ((d₁.transport.trans d₁.flatten) (d₁.model x)))
    rw [Diffeomorph.symm_apply_apply, oq]
    rfl
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨d₁.flatten (d₁.aa7 x), ⟨d₁.aa7 x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    change (d₂.transport.trans d₂.flatten)
        ((d₁.transport.trans d₁.flatten).symm ((d₁.transport.trans d₁.flatten) (d₁.model x))) =
      d₂.flatten (d₂.transport (d₂.model x))
    rw [Diffeomorph.symm_apply_apply, oq]
    rfl
private theorem zzQ
    (G : Qa (𝓡 3) (𝓡 3) E3 E3 ∞) (hG : ∀ y, G y 2 = y 2)
    (z : Real) (A B : Set E3) (hAB : G '' A = B) :
    ezL G hG z '' {x | Saddle.toE3 x z ∈ A} = {x | Saddle.toE3 x z ∈ B} := by
  have hlift (x : E2) : Saddle.toE3 (ezL G hG z x) z = G (Saddle.toE3 x z) :=
    de2 (hG (Saddle.toE3 x z))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Saddle.toE3 (ezL G hG z y) z ∈ B
    rw [hlift, ← hAB]
    exact mem_image_of_mem G hy
  · intro hx
    refine ⟨(ezL G hG z).symm x, ?_, (ezL G hG z).apply_symm_apply x⟩
    have hi := hlift ((ezL G hG z).symm x)
    rw [(ezL G hG z).apply_symm_apply] at hi
    change Saddle.toE3 ((ezL G hG z).symm x) z ∈ A
    have hm : G (Saddle.toE3 ((ezL G hG z).symm x) z) ∈ G '' A := by
      rw [hAB, ← hi]
      exact hx
    obtain ⟨y, hy, heq⟩ := hm
    exact G.injective heq ▸ hy
private theorem zzR
    (d₁ d₂ : alJ M P p e)
    (oq : d₂.model = d₁.model) (jg : d₂.scale = d₁.scale)
    (lC : d₂.ap8 = bYh d₁.ap8)
    {y : E2} (hy₁ : y ∈ closedBall 0 d₁.aPi)
    (hy₂ : dr9 y ∈ closedBall 0 d₂.aPi) :
    iHA d₁ d₂ (d₁.flatten (g (e (Real.sqrt d₁.scale • y)))) =
      d₂.flatten (g (e (dr9 (Real.sqrt d₁.scale • y)))) := by
  have mqJ : dr9 (dr9 y) = y := by
    ext i
    fin_cases i <;> simp
  have hm₂ := d₂.matching (dr9 y) hy₂
  rw [oq, lC, iHC, mqJ, jg,
    ← map_smul] at hm₂
  rw [← d₁.matching y hy₁]
  change (d₂.transport.trans d₂.flatten)
      ((d₁.transport.trans d₁.flatten).symm
        ((d₁.transport.trans d₁.flatten) (d₁.model (d₁.ap8 y)))) = _
  rw [Diffeomorph.symm_apply_apply]
  exact congrArg d₂.flatten hm₂
theorem zzS
    (d₁ d₂ : alJ M P p e)
    (j56 : d₁.model = Saddle.Nested.shear (3 / 10))
    (mqK : d₂.model = Saddle.Nested.shear (3 / 10))
    (jg : d₂.scale = d₁.scale)
    (lC : d₂.ap8 = bYh d₁.ap8)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - (x 0)^2 + (x 1)^2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ R : Qa (𝓡 2) (𝓡 2) E2 E2 ∞,
        R '' d₁.B (inner Real (M.v : E3) (g p) - t) =
          d₂.B (inner Real (M.v : E3) (g p) - t) ∧
        ∀ i, R (Saddle.toE2 (d₁.flatten (g (e (aUW t i 0))))) =
          Saddle.toE2 (d₂.flatten (g (e
            (aUW t (Equiv.swap (0 : Fin 2) 1 i) 0)))) := by
  let m := min d₁.aPi d₂.aPi
  have hm : 0 < m := lt_min d₁.cKT d₂.cKT
  have hroot : 0 < Real.sqrt d₁.scale := Real.sqrt_pos.mpr d₁.iO
  have oq : d₂.model = d₁.model := mqK.trans j56.symm
  have hG := zzO d₁ d₂ oq jg lC
  refine ⟨(Real.sqrt d₁.scale * m)^2, sq_pos_of_pos (mul_pos hroot hm), ?_⟩
  intro t ht
  let z := inner Real (M.v : E3) (g p) - t
  let R := ezL (iHA d₁ d₂) hG z
  refine ⟨R, zzQ _ hG z _ _
    (zzP d₁ d₂ oq), ?_⟩
  intro i
  let x := aUW t i 0
  let y := (Real.sqrt d₁.scale)⁻¹ • x
  have dz0 : ‖x‖^2 = t := by
    rw [EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> simp [x, aUW, a9v, b2L,
      Fin.sum_univ_two, Real.sq_sqrt ht.1.le]
  have hxnorm : ‖x‖ ≤ Real.sqrt d₁.scale * m := by
    nlinarith [ht.2, norm_nonneg x, mul_pos hroot hm]
  have cRs : ‖y‖ ≤ m := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot), inv_mul_eq_div]
    exact (div_le_iff₀ hroot).mpr (by nlinarith [hxnorm])
  have hy₁ : y ∈ closedBall 0 d₁.aPi :=
    mem_closedBall_zero_iff.mpr (cRs.trans (min_le_left _ _))
  have hy₂ : dr9 y ∈ closedBall 0 d₂.aPi := by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact cRs.trans (min_le_right _ _)
  have hcancel : Real.sqrt d₁.scale • y = x := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hroot.ne', one_smul]
  have ax7 : x ∈ e.source := hcancel ▸ d₁.dsa y hy₁
  have ju : d₁.flatten (g (e x)) 2 = z := by
    rw [cDg, zF x ax7]
    have bEx := iHu ht.1 i 0
    change -(x 0)^2 + (x 1)^2 = -t at bEx
    dsimp [z]
    linarith
  have amm := zzR d₁ d₂ oq jg lC hy₁ hy₂
  rw [hcancel, mqL] at amm
  change Saddle.toE2 (iHA d₁ d₂
    (Saddle.toE3 (Saddle.toE2 (d₁.flatten (g (e x)))) z)) = _
  rw [de2 ju, amm]
private theorem qqc
    (C : Fin 2 → S1 → E2) (hi : Injective (fun x : Fin 2 × S1 => C x.1 x.2)) :
    Disjoint (range (C 0)) (range (C 1)) := by
  apply disjoint_left.mpr
  rintro x ⟨q, hq⟩ ⟨u, hu⟩
  have heq := congrArg Prod.fst (hi (a₁ := (0, q)) (a₂ := (1, u)) (hq.trans hu.symm))
  exact (by decide : (0 : Fin 2) ≠ 1) heq
private theorem qqd
    (R : Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    {C₀ C₁ D₀ D₁ : S1 → E2}
    (h₀ : R '' range C₀ = range D₀) (h₁ : R '' range C₁ = range D₁)
    (ake : aOI C₀ C₁) : aOI D₀ D₁ := by
  obtain ⟨A, hA, hin⟩ := ake
  refine ⟨A.trans R, ?_, ?_⟩
  · change (R ∘ A) '' sphere (0 : E2) 1 = range D₁
    rw [image_comp, hA, h₁]
  · change range D₀ ⊆ (R ∘ A) '' ball (0 : E2) 1
    rw [image_comp, ← h₀]
    exact image_mono hin
theorem zzT
    (d₁ d₂ : alJ M P p e)
    (j56 : d₁.model = Saddle.Nested.shear (3 / 10))
    (mqK : d₂.model = Saddle.Nested.shear (3 / 10))
    (jg : d₂.scale = d₁.scale)
    (lC : d₂.ap8 = bYh d₁.ap8)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - (x 0)^2 + (x 1)^2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ C D : Fin 2 → S1 → E2,
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D i)) ∧
        Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
        Injective (fun x : Fin 2 × S1 => D x.1 x.2) ∧
        (⋃ i, range (C i)) = d₁.B (inner Real (M.v : E3) (g p) - t) ∧
        (⋃ i, range (D i)) = d₂.B (inner Real (M.v : E3) (g p) - t) ∧
        (∀ i, Saddle.toE2 (d₁.flatten (g (e (aUW t i 0)))) ∈ range (C i)) ∧
        (∀ i, Saddle.toE2 (d₂.flatten (g (e (aUW t i 0)))) ∈ range (D i)) ∧
        ∃ R : Qa (𝓡 2) (𝓡 2) E2 E2 ∞,
          (∀ i, R '' range (C i) = range (D (Equiv.swap (0 : Fin 2) 1 i))) ∧
          ((aOI (C 0) (C 1) ∧ aOI (D 1) (D 0)) ∨
            (aOI (C 1) (C 0) ∧ aOI (D 0) (D 1))) := by
  obtain ⟨ε, hε, aNA⟩ := zzS
    d₁ d₂ j56 mqK jg lC zF
  obtain ⟨r₁, δ₁, _, _, hδ₁, _, qqe, zzU⟩ :=
    zzV d₁ j56 zF
  obtain ⟨r₂, δ₂, _, _, hδ₂, _, qqf, zzW⟩ :=
    mqI d₂ zF
  refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), ?_⟩
  intro t ht
  have htε : t ∈ Ioc (0 : Real) ε := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht₁ : t ∈ Ioc (0 : Real) δ₁ :=
    ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ht₂ : t ∈ Ioc (0 : Real) δ₂ :=
    ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨R, hR, aCw⟩ := aNA t htε
  obtain ⟨C, hC, hiC, aJM, mqM, ake⟩ := zzU t ht₁
  obtain ⟨D, hD, hiD, qqg, eYu⟩ := zzW t ht₂
  have qqh (i : Fin 2) :
      Saddle.toE2 (d₁.flatten (g (e (aUW t i 0)))) ∈ range (C i) :=
    mqM i 0 ⟨neg_nonpos.mpr (bUy (ht₁.2.trans_lt qqe)).le,
      (bUy (ht₁.2.trans_lt qqe)).le⟩
  have qqi (i : Fin 2) :
      Saddle.toE2 (d₂.flatten (g (e (aUW t i 0)))) ∈ range (D i) :=
    eYu i 0 ⟨neg_nonpos.mpr (bUy (ht₂.2.trans_lt qqf)).le,
      (bUy (ht₂.2.trans_lt qqf)).le⟩
  let σ := Equiv.swap (0 : Fin 2) 1
  let E : Fin 2 → S1 → E2 := fun i => R ∘ C i
  let D' : Fin 2 → S1 → E2 := fun i => D (σ i)
  have hEdis : Disjoint (range (E 0)) (range (E 1)) := by
    simp only [E, range_comp]
    exact (disjoint_image_iff R.injective).mpr (qqc C hiC)
  have bbj : Disjoint (range (D' 0)) (range (D' 1)) := by
    simpa [D', σ] using (qqc D hiD).symm
  have hunion : (⋃ i, range (E i)) = ⋃ i, range (D' i) := by
    simp only [E, range_comp, ← image_iUnion, aJM, hR, ← qqg]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact mem_iUnion.mpr ⟨j, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨σ i, hi⟩
  have nZ (i : Fin 2) : (range (E i) ∩ range (D' i)).Nonempty := by
    refine ⟨R (Saddle.toE2 (d₁.flatten (g (e (aUW t i 0))))), ?_, ?_⟩
    · change _ ∈ range (R ∘ C i)
      rw [range_comp]
      exact mem_image_of_mem R (qqh i)
    · rw [aCw]
      exact qqi (σ i)
  have heq := zzX E D'
    (fun i => R.continuous.comp (hC i).contMDiff.continuous)
    (fun i => (hD (σ i)).contMDiff.continuous) hEdis bbj hunion nZ
  have hmatch (i : Fin 2) : R '' range (C i) = range (D (σ i)) := by
    simpa only [E, D', range_comp] using heq i
  refine ⟨C, D, hC, hD, hiC, hiD, aJM, qqg, qqh, qqi, R, hmatch, ?_⟩
  rcases ake with h | h
  · exact Or.inl ⟨h, by simpa [σ] using qqd R (hmatch 0) (hmatch 1) h⟩
  · exact Or.inr ⟨h, by simpa [σ] using qqd R (hmatch 1) (hmatch 0) h⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
private instance : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
theorem acax
    {α β : Type*} {e : α → OpenPartialHomeomorph X V3}
    {d : β → OpenPartialHomeomorph X V3}
    (he : j3 e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v)))) ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      Nonempty (oG e (frontier P.vY)) ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty := by
  let : CompactSpace T := a4X.symm.compactSpace
  let : T2Space T := a4X.isEmbedding.t2Space
  have hR : IsCompact R := (isCompact_closedBall (0 : V2) 1).prod isCompact_univ
  obtain ⟨a, ha, a8q, P, hPU, hmark, hopen, hC, _⟩ :=
    acaz he hd phi jw F j hj hemb hDR kZ lW hU hDU
  have kF : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) :=
    (hopen (1 / 2) (by norm_num) (by norm_num)).1
  obtain ⟨hK, hint, cW, adq, hcover, hne⟩ := P.a9y hR kF
  exact ⟨a, ha, a8q, P, hPU, hmark, hopen, P.efY hR he kF, hK,
    P.acaA he hR kF ha a8q hmark hC,
    hint, cW, adq, hcover, hne⟩
end PoincareMT.aY
end
