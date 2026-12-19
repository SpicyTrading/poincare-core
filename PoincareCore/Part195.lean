/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import PoincareCore.Part185
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => Continuous
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => StrictMono
local notation:max "Qi" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
variable {M : Type*} [Qb M] [T2Space M]
theorem zW6
    (F : Qa (S1 × Real) M) {l a b u : Real}
    (hla : l < a) (hbu : b < u)
    (hsource : F.source = univ ×ˢ Ioo l u)
    {h : M → Real} (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    {C : Set M} (ko : ∀ p ∈ C ∩ F.target, h p ∈ Icc a b) :
    IsClopen ((Subtype.val : C → M) ⁻¹' (F '' (univ ×ˢ Icc a b))) := by
  have aa9 : univ ×ˢ Icc a b ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    exact hsource ▸ ⟨hq, ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩⟩
  have hcompact : Qf (F '' (univ ×ˢ Icc a b)) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (F.continuousOn.mono aa9)
  have heq : (Subtype.val : C → M) ⁻¹' (F '' (univ ×ˢ Icc a b)) =
      Subtype.val ⁻¹' F.target := by
    ext p
    constructor
    · rintro ⟨z, hz, hzp⟩
      change (p : M) ∈ F.target
      exact hzp ▸ F.map_source (aa9 hz)
    · intro hp
      have hz := F.map_target hp
      have hh := ju (F.symm p).1 (F.symm p).2 (hsource ▸ hz).2
      rw [F.right_inv hp] at hh
      refine ⟨F.symm p, ⟨mem_univ _, ?_⟩, F.right_inv hp⟩
      rw [← hh]
      exact ko p ⟨p.property, hp⟩
  refine ⟨hcompact.isClosed.preimage continuous_subtype_val, ?_⟩
  rw [heq]
  exact F.open_target.preimage continuous_subtype_val
theorem zWx
    (F : Qa (S1 × Real) M) {l a b u : Real}
    (hla : l < a) (hbu : b < u)
    (hsource : F.source = univ ×ˢ Ioo l u)
    {h : M → Real} (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    {C : Set M} (hC : IsPreconnected C)
    (ko : ∀ p ∈ C ∩ F.target, h p ∈ Icc a b)
    (nZ : (C ∩ F '' (univ ×ˢ Icc a b)).Nonempty) :
    C ⊆ F '' (univ ×ˢ Icc a b) := by
  have hclopen := zW6 F hla hbu hsource ju ko
  obtain ⟨p, hpC, hpF⟩ := nZ
  have xO := hC.subset_connectedComponentIn hpC (Subset.rfl : C ⊆ C)
  intro y hy
  have dWH := xO hy
  rw [connectedComponentIn_eq_image hpC] at dWH
  obtain ⟨q, hq, rfl⟩ := dWH
  exact hclopen.connectedComponent_subset hpF hq
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private def bbh : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
private theorem gNV (x : E2) : bbh (bbh x) = x :=
  bbh.symm_apply_apply x
private theorem j51 (x : E2) :
    bbh x = WithLp.toLp 2 ![-x 0, x 1] := rfl
private theorem bM0 (A : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) :
    frontier (A '' closedBall 0 1) = A '' sphere (0 : E2) 1 := by
  have h := A.toHomeomorph.image_frontier (closedBall (0 : E2) 1)
  rw [frontier_closedBall _ one_ne_zero] at h
  exact h.symm
theorem zzp
    (C D : Fin 2 → S1 → E2)
    (hC : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i))
    (hD : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (ake : ∀ i j, i ≠ j → (aOI (C i) (C j) ↔ aOI (D i) (D j)))
    {r t w a ρ : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hρ : 0 < ρ) (hρa : ρ < a) (haw : a < w) (hwr : w ≤ aFW r t)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈ range (C i) ∩ range (D i))
    (eeK : ∀ x ∈ aiU r, x ∈ range (C 0) ∪ range (C 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (mqC : ∀ x ∈ aiU r, x ∈ range (D 0) ∪ range (D 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    ρ < r ∧ ∃ K : Set E2, Qf K ∧ Disjoint K (agC ρ) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' range (C i) = range (D i)) ∧
        ∃ U : Set E2, IsOpen U ∧ agC ρ ⊆ U ∧ ∀ u, EqOn (Φ u) id U := by
  classical
  choose A hA using fun i => fqG (C i) (hC i)
  choose B hB using fun i => fqG (D i) (hD i)
  have hn (i j : Fin 2) (hij : i ≠ j) :
      (A i '' closedBall 0 1 ⊆ A j '' ball 0 1) ↔
        B i '' closedBall 0 1 ⊆ B j '' ball 0 1 := by
    rw [← iHx (C i) (C j) (A i) (A j) (hA i) (hA j),
      ← iHx (D i) (D j) (B i) (B j) (hB i) (hB j)]
    exact ake i j hij
  have he : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1) := by
    intro i s hs
    rw [hA i, hB i]
    exact u6 i s hs
  have hAl : ∀ x ∈ aiU r,
      x ∈ (A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t := by simpa only [hA] using eeK
  have hBl : ∀ x ∈ aiU r,
      x ∈ (B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t := by simpa only [hB] using mqC
  have akj : ∃ K : Set E2, Qf K ∧ Disjoint K (agC ρ) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        ∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1 := by
    by_cases h10 : A 1 '' closedBall 0 1 ⊆ A 0 '' ball 0 1
    · obtain ⟨_, K, hK, _, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch, _⟩ :=
        qp3 A B h10
          ((hn 1 0 (by decide)).mp h10) hr ht htr hρ hρa haw hwr he hAl hBl
      exact ⟨K, hK, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch⟩
    by_cases h01 : A 0 '' closedBall 0 1 ⊆ A 1 '' ball 0 1
    · let swap : Fin 2 → Fin 2 := fun i => 1 - i
      have hswap (i : Fin 2) : swap (swap i) = i := by fin_cases i <;> rfl
      let A' (i : Fin 2) := (A (swap i)).trans bbh
      let B' (i : Fin 2) := (B (swap i)).trans bbh
      have hA' : A' 1 '' closedBall 0 1 ⊆ A' 0 '' ball 0 1 := by
        change (bbh ∘ A 0) '' closedBall 0 1 ⊆ (bbh ∘ A 1) '' ball 0 1
        simpa only [image_comp] using image_mono (f := bbh) h01
      have hB' : B' 1 '' closedBall 0 1 ⊆ B' 0 '' ball 0 1 := by
        change (bbh ∘ B 0) '' closedBall 0 1 ⊆ (bbh ∘ B 1) '' ball 0 1
        simpa only [image_comp] using image_mono (f := bbh) ((hn 0 1 (by decide)).mp h01)
      have qp4 (i : Fin 2) (s : Real) :
          bbh (bcQ t (WithLp.toLp 2 ![s, (swap i : Real)])) =
            bcQ t (WithLp.toLp 2 ![s, (i : Real)]) := by
        fin_cases i <;> ext j <;> fin_cases j <;>
          norm_num [j51, swap, bcQ, b7o, b2L]
      have he' : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
          bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈
            (A' i '' sphere (0 : E2) 1) ∩ (B' i '' sphere (0 : E2) 1) := by
        intro i s hs
        obtain ⟨ha, hb⟩ := he (swap i) s hs
        constructor
        · change _ ∈ (bbh ∘ A (swap i)) '' sphere (0 : E2) 1
          rw [image_comp, ← qp4 i s]
          exact mem_image_of_mem _ ha
        · change _ ∈ (bbh ∘ B (swap i)) '' sphere (0 : E2) 1
          rw [image_comp, ← qp4 i s]
          exact mem_image_of_mem _ hb
      have qp5 (F : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
          (hl : ∀ x ∈ aiU r,
            x ∈ (F 0 '' sphere (0 : E2) 1) ∪ (F 1 '' sphere (0 : E2) 1) →
              -(x 0)^2 + (x 1)^2 = -t) :
          ∀ x ∈ aiU r,
            x ∈ ((F (swap 0)).trans bbh '' sphere (0 : E2) 1) ∪
              ((F (swap 1)).trans bbh '' sphere (0 : E2) 1) →
              -(x 0)^2 + (x 1)^2 = -t := by
        intro x hx hm
        have hxR : bbh x ∈ aiU r := by simpa [j51, aiU] using hx
        have hmR : bbh x ∈ (F 0 '' sphere (0 : E2) 1) ∪ (F 1 '' sphere (0 : E2) 1) := by
          rcases hm with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
          · right
            refine ⟨y, hy, ?_⟩
            have hh := congrArg bbh hxy
            change bbh (bbh (F 1 y)) = bbh x at hh
            simpa only [gNV] using hh
          · left
            refine ⟨y, hy, ?_⟩
            have hh := congrArg bbh hxy
            change bbh (bbh (F 0 y)) = bbh x at hh
            simpa only [gNV] using hh
        simpa [j51] using hl (bbh x) hxR hmR
      obtain ⟨_, K, hK, _, cr4, Ψ, h0, hΨ, hΨi, hfix, hmatch, _⟩ :=
        qp3 A' B' hA' hB'
          hr ht htr hρ hρa haw hwr he' (qp5 A hAl) (qp5 B hBl)
      let Φ (u : Real) := (bbh.trans (Ψ u)).trans bbh
      refine ⟨bbh '' K, hK.image bbh.continuous, ?_, Φ, ?_, ?_, ?_, ?_, ?_⟩
      · apply disjoint_left.mpr
        rintro x ⟨y, hy, rfl⟩ hx
        exact disjoint_left.mp cr4 hy (by simpa [j51, agC] using hx)
      · intro x
        change bbh (Ψ 0 (bbh x)) = x
        rw [h0, gNV]
      · exact bbh.contDiff.comp
          (hΨ.comp (contDiff_fst.prodMk (bbh.contDiff.comp contDiff_snd)))
      · exact bbh.contDiff.comp
          (hΨi.comp (contDiff_fst.prodMk (bbh.contDiff.comp contDiff_snd)))
      · intro u x hx
        have hnK : bbh x ∉ K := fun hh => hx ⟨bbh x, hh, gNV x⟩
        change bbh (Ψ u (bbh x)) = x
        rw [hfix u _ hnK, gNV]
      · intro i
        have hm := hmatch (swap i)
        change Ψ 1 '' ((bbh ∘ A (swap (swap i))) '' closedBall 0 1) =
          (bbh ∘ B (swap (swap i))) '' closedBall 0 1 at hm
        rw [hswap, image_comp, image_comp] at hm
        change (bbh ∘ Ψ 1 ∘ bbh) '' (A i '' closedBall 0 1) = _
        rw [image_comp, image_comp, hm, ← image_comp]
        simp only [Function.comp_def, gNV]
        exact image_id _
    have hdim : 1 < Module.rank Real E2 := by rw [← Module.finrank_eq_rank]; norm_num
    have aSX : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1) := by
      have hs : Disjoint (A 0 '' sphere (0 : E2) 1) (A 1 '' sphere (0 : E2) 1) := by
        rwa [hA 0, hA 1]
      rcases (A 0).toHomeomorph.f26
        (A 1).toHomeomorph hdim hs with h | h | h
      · exact h
      · exact (h01 h).elim
      · exact (h10 h).elim
    have avM : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1) := by
      have hs : Disjoint (B 0 '' sphere (0 : E2) 1) (B 1 '' sphere (0 : E2) 1) := by
        rwa [hB 0, hB 1]
      rcases (B 0).toHomeomorph.f26
        (B 1).toHomeomorph hdim hs with h | h | h
      · exact h
      · exact (h01 ((hn 0 1 (by decide)).mpr h)).elim
      · exact (h10 ((hn 1 0 (by decide)).mpr h)).elim
    obtain ⟨_, K, hK, _, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch, _⟩ :=
      zzq A B aSX avM
        hr ht htr (hρ.trans (hρa.trans haw)) hwr hρ hρa haw
        (by simpa using he 0) (by simpa using he 1)
        (by simpa only [bM0] using hAl) (by simpa only [bM0] using hBl)
    exact ⟨K, hK, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch⟩
  obtain ⟨K, hK, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch⟩ := akj
  refine ⟨hρa.trans ((haw.trans_le hwr).trans (gNW hr ht htr)),
    K, hK, cr4, Φ, h0, hΦ, hΦi, hfix, ?_, Kᶜ, hK.isClosed.isOpen_compl, ?_, ?_⟩
  · intro i
    rw [← hA i, ← hB i, ← bM0, ← bM0, ← hmatch i]
    exact (Φ 1).toHomeomorph.image_frontier _
  · intro x hx hmem
    exact disjoint_left.mp cr4 hmem hx
  · intro u x hx
    exact hfix u x hx
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3}
private theorem rfv
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {S : Set X} (s : oG e S) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = F '' S := by
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have hsK : e5 e s.map K.space := hKs.symm ▸ s.afd
  obtain ⟨J, hJ, hJs⟩ :=
    (hsK.aQN K hK hF).a9z
  have himage : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [s.map_eq ⟨z, hz⟩]
      exact (s.parametrization ⟨z, hz⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      exact ⟨z, z.property, (s.map_eq z).trans (congrArg Subtype.val hz)⟩
  refine ⟨J, hJ, ?_⟩
  rw [hJs, hKs, image_comp, himage]
variable [T2Space X]
theorem j3.abyu
    {L : Set X} (he : j3 e L) (hL : Qf L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (hSL : ∀ i, S i ⊆ frontier L) :
    ∃ (s : Finset (L ∪ q '' I : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 5 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (b : I ≃ₜ (A 2).space),
      Qf C ∧ L ∪ q '' I ⊆ interior C ∧ Qe F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' L ∧
      (A 1).space = F '' frontier L ∧ (A 2).space = F '' (q '' I) ∧
      (A 3).space = F '' S 0 ∧ (A 4).space = F '' S 1 ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qg g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      b.f8 ∧ (∀ t : I, (b t : s → ℝ × V3) = F (q t)) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have lP : Qf (L ∪ q '' I) :=
    hL.union (isCompact_Icc.image_of_continuousOn hq.continuousOn)
  obtain ⟨s, F, C, K0, H0, hC, iXw, _, hK0, hFc, hF, hH0, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover lP isOpen_univ (subset_univ _)
  have hLC : L ⊆ C := fun _ hx => interior_subset (iXw (Or.inl hx))
  have hqC : MapsTo q I C := fun _ ht =>
    interior_subset (iXw (Or.inr ⟨_, ht, rfl⟩))
  have awv : InjOn F C := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H0.injective (Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))))
  have aGr : K0.space = F '' C := by
    apply Subset.antisymm
    · intro z hz
      refine ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property, ?_⟩
      exact (hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hH0 ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  obtain ⟨P0, B0, _, hP0, _, hB0, bgh, bQJ, _, _⟩ :=
    OpenPartialHomeomorph.egO
      e he.cover hFc hF hL (awv.mono hLC) he.halfspace
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨T, hT, hTI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have hqT : e5 e q T.space := hTI.symm ▸ hq
  have hFq : fF (F ∘ q) I := by
    simpa only [hTI] using hqT.aQN T hT hF
  obtain ⟨Pq, hPq, rfx⟩ := hFq.a9z
  obtain ⟨b0, hb0, iXv⟩ := hFq.akI
    (fun x hx y hy hxy => hqi hx hy (awv (hqC hx) (hqC hy) hxy))
  obtain ⟨S0, hS0, kdM⟩ := rfv (aaW 0) F hF
  obtain ⟨S1, hS1, rfy⟩ := rfv (aaW 1) F hF
  let J : Fin 5 → SimplicialComplex ℝ (s → ℝ × V3) := ![P0, B0, Pq, S0, S1]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hP0
    · exact hB0
    · exact hPq
    · exact hS0
    · exact hS1
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    rw [aGr]
    fin_cases i
    · change P0.space ⊆ F '' C
      rw [bgh]
      exact image_mono hLC
    · change B0.space ⊆ F '' C
      rw [bQJ]
      exact image_mono (he.closed.frontier_subset.trans hLC)
    · change Pq.space ⊆ F '' C
      rw [rfx, image_comp]
      exact image_mono (image_subset_iff.mpr hqC)
    · change S0.space ⊆ F '' C
      rw [kdM]
      exact image_mono ((hSL 0).trans (he.closed.frontier_subset.trans hLC))
    · change S1.space ⊆ F '' C
      rw [rfy]
      exact image_mono ((hSL 1).trans (he.closed.frontier_subset.trans hLC))
  obtain ⟨K, A, hK, asp, hA⟩ :=
    K0.b27 hK0 J hJ hJK
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  have hA0 : (A 0).space = F '' L := (hA 0).2.1.trans bgh
  have hA1 : (A 1).space = F '' frontier L := (hA 1).2.1.trans bQJ
  have hA2 : (A 2).space = (F ∘ q) '' I := (hA 2).2.1.trans rfx
  have hA3 : (A 3).space = F '' S 0 := (hA 3).2.1.trans kdM
  have hA4 : (A 4).space = F '' S 1 := (hA 4).2.1.trans rfy
  let b : I ≃ₜ (A 2).space := b0.trans (Homeomorph.setCongr hA2.symm)
  have hb : b.f8 := hb0.trans
    (Homeomorph.cD4 hA2.symm (A 2) (hK.subset (hA 2).1) hA2)
  have atC (t : I) : (b t : s → ℝ × V3) = F (q t) := iXv t
  let x0 : C := ⟨q 0, hqC ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K hK H F (Subset.refl C) x0 hHF r8
  refine ⟨s, F, C, K, A, H, g, b, hC, iXw, hFc, hF, hK, ?_,
    asp.aaN.trans aGr, hA0, hA1, ?_, hA3, hA4, hHF, hgc, hg,
    abw, hb, atC, r8⟩
  · exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩
  · rw [hA2, image_comp]
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qi E] {T : azB E}
local notation "I" => Icc (-1 : ℝ) 1
theorem dZQ.f7X (P : dZQ T)
    (p : (T.marked 2).vertices) : Nonempty (kmn P p) := by
  classical
  let q := T.ak6 {(p : E)} ∩ (T.marked 2).space
  let Q := T.ak6 {(p : E)}
  let A := T.aCI {(p : E)} ∩ (T.marked 1).space
  let J := {s : Finset E // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}
  have f7Y : {s : Finset E | s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}.Finite :=
    (T.aDd 2).subset (fun _ hs => hs.1)
  let : Finite J := f7Y.to_subtype
  let K := J ⊕ PLift ((p : E) ∈ (T.marked 1).space)
  let G : ((p : E) ∈ (T.marked 1).space) → reB P p :=
    fun hp => Classical.choice (P.iWF p hp)
  let S : K → Set E := fun i => match i with
    | .inl s => T.aCI s
    | .inr _ => A
  let f : K → E × ℝ → E := fun i => match i with
    | .inl s => P.map s
    | .inr h => (G h.down).map
  have hqB : q ⊆ T.aCI {(p : E)} := (T.duV p).1
  have hAQ : A ⊆ q := by
    change A ⊆ T.ak6 {(p : E)} ∩ (T.marked 2).space
    rw [T.cWy]
    exact subset_union_right
  have hstrict (s : J) : {(p : E)} ⊂ (s : Finset E) := by
    apply (Finset.singleton_subset_iff.mpr s.property.2.2).ssubset_of_ne
    intro he
    have hc := s.property.2.1
    rw [← he, Finset.card_singleton] at hc
    omega
  have htarget (s : J) : T.ad3 s ⊆ Q :=
    T.eiS p.property (hstrict s)
  have hSq (i : K) : S i ⊆ q := by
    rcases i with s | h
    · exact fun _ hx => ⟨htarget s hx.1, hx.2⟩
    · exact hAQ
  have ezR {x : E} (hxN : x ∈ (T.aiQ p).space)
      (hxF : x ∈ (T.marked 1).space) : (p : E) ∈ (T.marked 1).space :=
    T.m1t p hxN hxF
  have hcover : (⋃ i : K, S i) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hSq i hi
    · intro x hx
      rw [show q = T.ak6 {(p : E)} ∩ (T.marked 2).space from rfl,
        T.iXd] at hx
      rcases hx with hx | hx
      · simp only [mem_iUnion] at hx
        obtain ⟨s, hs, hc, hp, hx⟩ := hx
        exact mem_iUnion.mpr ⟨Sum.inl ⟨s, hs, by omega, hp⟩, hx⟩
      · have hp := ezR ((T.cpR p).subset hx.1).1 hx.2
        exact mem_iUnion.mpr ⟨Sum.inr ⟨hp⟩, hx⟩
  have bNq : (⋃ i : K, S i ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  have iXe (s : J) {x : E} (hx : x ∈ T.aCI s)
      (hxF : x ∈ (T.marked 1).space) :
      (s : Finset E) ∈ (T.marked 1).faces ∧ (s : Finset E).card = 2 ∧
        x = (s : Finset E).centroid ℝ id := by
    have hsF : (s : Finset E) ∈ (T.marked 1).faces := by
      by_contra hn
      exact (T.iW3 s.property.1 hn).subset ⟨hx, hxF⟩
    have hle := T.gWv s.property.1
    have hlo := s.property.2.1
    have hne : (s : Finset E).card ≠ 3 :=
      fun hc => T.m1d s.property.1 hc hsF
    have hc : (s : Finset E).card = 2 := by omega
    exact ⟨hsF, hc, (T.duT s.property.1 hc hsF).subset ⟨hx, hxF⟩⟩
  have eiT (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : x ∈ S (.inr h) ×ˢ I) :
      f (.inl s) x = f (.inr h) x := by
    obtain ⟨hsF, hc, hcenter⟩ := iXe s hx.1 hy.1.2
    have he : x = ((s : Finset E).centroid ℝ id, x.2) := Prod.ext hcenter rfl
    change P.map s x = (G h.down).map x
    rw [he]
    exact ((G h.down).dYB s s.property.1 hsF s.property.2.2 hc x.2 hx.2).symm
  have hagree (i j : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) (hy : x ∈ S j ×ˢ I) :
      f i x = f j x := by
    rcases i with s | h <;> rcases j with t | k
    · exact P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1
        x ⟨⟨hx.1, hy.1⟩, hx.2⟩
    · exact eiT s k x hx hy
    · exact (eiT t h x hy hx).symm
    · rfl
  have cV6 (i : K) : fF (f i) (S i ×ˢ I) := by
    rcases i with s | h
    · exact P.afd s s.property.1 s.property.2.1
    · exact (G h.down).afd
  have iXf (i : K) : MapsTo (f i) (S i ×ˢ I) Q := by
    rcases i with s | h
    · intro x hx
      exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩)
    · intro x hx
      have hF := (G h.down).image_eq.subset ⟨x, hx, rfl⟩
      exact Or.inr hF
  have iXg (i : K) (x : E) (hx : x ∈ S i) : f i (x, 0) = x := by
    rcases i with s | h
    · exact P.central s s.property.1 s.property.2.1 x hx
    · exact (G h.down).central x hx
  have iXh (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      0 ≤ T.height p (f i x) ↔ 0 ≤ x.2 := by
    rcases i with s | h
    · exact P.positive s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).positive x hx
  have iXi (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      T.height p (f i x) ≤ 0 ↔ x.2 ≤ 0 := by
    rcases i with s | h
    · exact P.negative s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).negative x hx
  have fw1 (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      f i x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    rcases i with s | h
    · exact P.proper s s.property.1 s.property.2.1 x hx
    · exact iff_of_true ((G h.down).image_eq.subset ⟨x, hx, rfl⟩).2 hx.1.2
  have fw2 (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x y : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : y ∈ S (.inr h) ×ˢ I)
      (he : f (.inl s) x = f (.inr h) y) : x = y := by
    have hyF : f (.inr h) y ∈ (T.marked 1).space :=
      ((G h.down).image_eq.subset ⟨y, hy, rfl⟩).2
    have hxF : x.1 ∈ (T.marked 1).space := (fw1 (.inl s) x hx).mp (he.symm ▸ hyF)
    have hx' : x ∈ S (.inr h) ×ˢ I := ⟨⟨hqB (hSq (.inl s) hx.1), hxF⟩, hx.2⟩
    exact (G h.down).injective hx' hy ((eiT s h x hx hx').symm.trans he)
  have iXj (i j : K) (x y : E × ℝ)
      (hx : x ∈ S i ×ˢ I) (hy : y ∈ S j ×ˢ I) (he : f i x = f j y) : x = y := by
    rcases i with s | h <;> rcases j with t | k
    · change P.map s x = P.map t y at he
      have hy0 : P.map s x ∈ T.ad3 s :=
        (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
      have hy1 : P.map s x ∈ T.ad3 t := he.symm ▸
        (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzx⟩ :=
        (P.cEu s s.property.1 s.property.2.1
          t t.property.1 t.property.2.1).symm.subset ⟨hy0, hy1⟩
      have bcz : z = x := P.injective s s.property.1 s.property.2.1
        ⟨hz.1.1, hz.2⟩ hx hzx
      subst z
      exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
        ((P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1 x hz).symm.trans he)
    · exact fw2 s k x y hx hy he
    · exact (fw2 t h y x hy hx he.symm).symm
    · exact (G h.down).injective hx hy he
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ i : K, S i ×ˢ I then
    f (mem_iUnion.mp hx).choose x else 0
  have hvalue (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) : g x = f i x := by
    have hu : x ∈ ⋃ i : K, S i ×ˢ I := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact hagree _ i x (mem_iUnion.mp hu).choose_spec hx
  have abw : fF g (q ×ˢ I) := by
    rw [← bNq]
    exact fF.iUnion fun i =>
      (cV6 i).congr (fun x hx => (hvalue i x hx).symm)
  refine ⟨{
    map := g
    afd := abw
    injective := ?_
    inside := ?_
    central := ?_
    positive := ?_
    negative := ?_
    proper := ?_
    fwX := ?_
    fwY := ?_ }⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (bNq.symm.subset hy)
    exact iXj i k x y hi hk
      ((hvalue i x hi).symm.trans (he.trans (hvalue k y hk)))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXf i hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue i (x, 0) ⟨hi, by norm_num⟩).trans (iXg i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXh i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXi i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact fw1 i x hi
  · intro s hs hc hp x hx
    exact hvalue (.inl ⟨s, hs, hc, hp⟩) x hx
  · intro x hx
    have hp := ezR hx.1 hx.2
    obtain ⟨y, hy, hyx⟩ := (G hp).image_eq.symm.subset hx
    exact ⟨y, ⟨hAQ hy.1, hy.2⟩, (hvalue (.inr ⟨hp⟩) y hy).trans hyx⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qi E]
  [Qb X] [Nonempty X]
variable (K : SimplicialComplex ℝ E)
local notation "Edges" => {s : K.faces // Finset.card (Subtype.val s) = 2}
local notation "Faces" => {s : K.faces // Finset.card (Subtype.val s) = 3}
theorem j3.abBv
    {e : ι → Qa X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (f : E → X) (hfY : MapsTo f K.space Y)
    (B : K.vertices → Qa X V3)
    (lV : ∀ v i, (e i).symm.trans (B v) ∈ jz V3)
    (hsource : ∀ v : K.vertices, MapsTo f (K.jZ v).space (B v).source)
    (jU : ∀ v : K.vertices, (K.jZ v).n9 (B v ∘ f))
    (ayi : ∀ v, Disjoint (B v).source F ∨ ∃ ell : V3 →ᴬ[ℝ] ℝ,
      (∀ y ∈ (B v).source, y ∈ N ↔ 0 ≤ ell (B v y)) ∧
      ∀ y ∈ (B v).source, y ∈ F ↔ ell (B v y) = 0) :
    ∃ (a b : Edges → K.vertices) (v : Faces → K.vertices)
      (T0 R : SimplicialComplex ℝ E) (L : Faces → SimplicialComplex ℝ E)
      (Q : Edges → SimplicialComplex ℝ E) (C : Faces → SimplicialComplex ℝ E)
      (T : SimplicialComplex ℝ E) (G0 : C(I × T0.space, X))
      (G : C(I × K.space, X)) (g0 g : E → X) (p : K.vertices → C(I, X)),
      (∀ k, (a k : E) ≠ b k) ∧
      (∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val) ∧
      (∀ s, (v s : E) ∈ s.val.val) ∧
      T0.faces.Finite ∧ T0 ≤ K ∧ T0.space = ⋃ k, segment ℝ (a k : E) (b k : E) ∧
      R.faces.Finite ∧ R.aqi T0 ∧
      (∀ s, L s ≤ R ∧ (L s).space = frontier (convexHull ℝ (s.val.val : Set E)) ∧
        (∀ z ∈ R.faces, (∀ x ∈ z, x ∈ (L s).vertices) → z ∈ (L s).faces)) ∧
      (∀ k, Q k ≤ R ∧ (Q k).space = segment ℝ (a k : E) (b k : E) ∧
        ∀ z ∈ R.faces, (∀ x ∈ z, x ∈ (Q k).vertices) → z ∈ (Q k).faces) ∧
      T.faces.Finite ∧ T.space = K.space ∧ T.faces = ⋃ s, (C s).faces ∧
      (∀ s, (C s).faces.Finite ∧ (C s).space = convexHull ℝ (s.val.val : Set E) ∧
        L s ≤ C s ∧ C s ≤ T ∧
        (C s).vertices = insert (s.val.val.centroid ℝ id) (L s).vertices ∧
        (∀ z ∈ (L s).faces, insert (s.val.val.centroid ℝ id) z ∈ (C s).faces) ∧
        (∀ z, z ∈ (C s).faces ↔ z.Nonempty ∧
          (z.erase (s.val.val.centroid ℝ id) = ∅ ∨ z.erase (s.val.val.centroid ℝ id) ∈ (L s).faces)) ∧
        (C s).n9 (B (v s) ∘ g) ∧ g (s.val.val.centroid ℝ id) ∉ F ∧
        EqOn g g0 (frontier (convexHull ℝ (s.val.val : Set E))) ∧
        MapsTo g (C s).space (B (v s)).source) ∧
      (∀ w, p w 0 = f w) ∧ (∀ w t, p w t ∈ Y) ∧
      (∀ w : K.vertices, f w ∉ F → ∀ t, p w t = f w) ∧
      (∀ w (t : I), 0 < (t : ℝ) → p w t ∉ F) ∧
      (∀ w : K.vertices, g0 w ∉ F) ∧
      (∀ k, (segment ℝ (a k : E) (b k : E) ∩ g0 ⁻¹' F).Subsingleton) ∧
      (∀ z ∈ T.faces, z.card = 2 → ∃ x ∈ z, g x ∉ F) ∧
      (∀ k (t r : I) (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T0.space),
        G0 (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (B (a k)).source ∧
        B (a k) (G0 (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) =
          AffineMap.lineMap (B (a k) (p (a k) t)) (B (a k) (p (b k) t)) (r : ℝ)) ∧
      (∀ k (t : I) (ha : (a k : E) ∈ T0.space) (hb : (b k : E) ∈ T0.space),
        G0 (t, ⟨a k, ha⟩) = p (a k) t ∧ G0 (t, ⟨b k, hb⟩) = p (b k) t) ∧
      (∀ x : T0.space, G0 (0, x) = f x) ∧ (∀ x : T0.space, G0 (1, x) = g0 x) ∧
      (∀ s (t : I) (x : (L s).space) (hxK : (x : E) ∈ K.space) (hxT : (x : E) ∈ T0.space),
        G (t, ⟨x, hxK⟩) = G0 (t, ⟨x, hxT⟩)) ∧
      ((∀ x ∈ frontier K.space, f x ∉ F) →
        (∀ (t : I) (x : K.space), (x : E) ∈ frontier K.space → G (t, x) = f x) ∧
        EqOn g f (frontier K.space) ∧ (∀ x ∈ frontier K.space, g x ∉ F)) ∧
      (∀ z, G z ∈ Y) ∧ (∀ x : K.space, G (0, x) = f x) ∧
      (∀ x : K.space, G (1, x) = g x) ∧ e5 e g K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨a, b, v, W, T0, G0, g0, p, hab, hpair, hv, hW, hT0, rgI, eUg,
    hp0, hpY, bM6, c5L, hG0Y, oA, adh, j6, gtX, d6n, hg0⟩ :=
    hN.abBq hY j8 K hK f hfY B lV hsource jU
  obtain ⟨R, L, Q, Ds, hR, hRT, hL, hQ, eiZ, hDs, hDs0, hDs1, abBw⟩ :=
    K.abBl hK hdim a b hab hpair T0 hT0 eUg G0
      f g0 gtX d6n hg0 (fun s => B (v s)) (fun s => lV (v s)) W adh
  let D : C(I × R.space, X) := G0.comp
    ⟨fun z => (z.1, ⟨z.2, hRT.aaN.subset z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have gWK (s : Faces) (t : I) (x : (L s).space) :
      D (t, ⟨x, zV (hL s).1 x.property⟩) ∈ (B (v s)).source ∧
      B (v s) (D (t, ⟨x, zV (hL s).1 x.property⟩)) ∈ W s := by
    have hx : (x : E) ∈ frontier (convexHull ℝ (s.val.val : Set E)) := (hL s).2.1.subset x.property
    have hh := abBw s (t, ⟨x, hx⟩)
    rw [hDs s t ⟨x, hx⟩ (eiZ s hx)] at hh
    exact hh
  have ab8 (s : Faces) : s.val.val ∈ (K.jZ (v s)).faces := by
    refine ⟨s.val.property, ?_⟩
    simpa only [Finset.insert_eq_of_mem (hv s)] using s.val.property
  choose A hA using fun s : Faces => jU (v s) s.val.val (ab8 s)
  have hfW (s : Faces) : MapsTo (A s) (convexHull ℝ (s.val.val : Set E)) (W s) := by
    intro x hx
    rw [← hA s hx]
    exact (hW s).2.2.2.2 hx
  obtain ⟨C, T, G, g, hT, hTK, du1, hC, abBx, hGD, hG0, hG1, hg⟩ :=
    hN.abA7 hY j8 K hK hdim hcv hne R hR L
      (fun s => (hL s).1) (fun s => (hL s).2.1) (fun s => B (v s))
      (fun s => lV (v s)) f g0 A
      (fun s _ hx => hsource (v s) (convexHull_subset_space (ab8 s) hx)) hA
      (fun s => (hL s).2.2.2) W (fun s => (hW s).1) (fun s => (hW s).2.1)
      (fun s => (hW s).2.2.1) (fun s => (hW s).2.2.2.1) hfW D gWK
      (fun x => gtX ⟨x, hRT.aaN.subset x.property⟩)
      (fun x => d6n ⟨x, hRT.aaN.subset x.property⟩)
  have abBy (w : K.vertices) : Disjoint (B w).source F ∨ ∃ ell : V3 →ᴬ[ℝ] ℝ,
      ∀ y ∈ (B w).source, y ∈ F ↔ ell (B w y) = 0 := by
    rcases ayi w with hd | ⟨ell, _, hf⟩
    · exact Or.inl hd
    · exact Or.inr ⟨ell, hf⟩
  obtain ⟨kmY, mD, _⟩ := K.abBg hK hdim hcv hne
    a b hpair T0 eUg G0 g0 p (fun w => c5L w 1 (by norm_num)) d6n j6 B oA abBy
  have m2Q (k : Edges) : (Q k).space = convexHull ℝ (k.val.val : Set E) := by
    rw [← hpair k, Finset.coe_pair, convexHull_pair]
    exact (hQ k).2.1
  have dJJ : ∀ z ∈ T.faces, z.card = 2 → ∃ x ∈ z, g x ∉ F := by
    apply abBz K R T hdim L C Q
      (fun s => (hL s).1) (fun s => (hL s).2.1) (fun k => (hQ k).1) m2Q du1
    · intro s
      obtain ⟨_, _, _, _, _, _, hf, _⟩ := hC s
      exact hf
    · intro s
      obtain ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ := hC s
      exact hb
    · intro s
      obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := hC s
      exact ha
    · intro x hx
      exact kmY ⟨x, hx⟩
    · intro z hz hc x hx hxF y hy hyF
      let k : Edges := ⟨⟨z, hz⟩, hc⟩
      have acW : convexHull ℝ (z : Set E) = segment ℝ (a k : E) (b k : E) := by
        rw [show z = k.val.val from rfl, ← hpair k, Finset.coe_pair, convexHull_pair]
      exact mD k ⟨acW.subset hx, hxF⟩ ⟨acW.subset hy, hyF⟩
  refine ⟨a, b, v, T0, R, L, Q, C, T, G0, G, g0, g, p, hab, hpair, hv,
    hT0, rgI, eUg, hR, hRT, fun s => ⟨(hL s).1, (hL s).2.1, (hL s).2.2.1⟩,
    hQ, hT, hTK, du1, ?_, hp0, hpY, bM6, c5L, kmY, mD, dJJ,
    oA, j6, gtX, d6n,
    ?_, ?_, ?_, hG0, hG1, hg⟩
  · intro s
    obtain ⟨hc, hs, hl, ht, hv, hcone, q7, aae, hoff, hbound, hmap⟩ := hC s
    exact ⟨hc, hs, hl, ht, hv, hcone, q7, aae, hoff, hbound, fun _ hx => (hmap _ hx).1⟩
  · intro s t x hxK hxT
    exact hGD s t x hxK
  · intro fq
    have nT := abBA K hK hdim hcv hne a b hpair
      T0 eUg G0 f p F fq bM6 B hsource jU oA j6
    have oL (t : I) (x : K.space) (hx : (x : E) ∈ frontier K.space) : G (t, x) = f x := by
      obtain ⟨s, hs, hsc, hxs⟩ := K.kmS hK hcv hne x.property
      have hsc3 : s.card = 3 := by omega
      let si : Faces := ⟨⟨s, hs⟩, hsc3⟩
      have hxf : (x : E) ∈ frontier (convexHull ℝ (si.val.val : Set E)) :=
        ⟨subset_closure hxs, fun h => hx.2 (interior_mono (K.convexHull_subset_space hs) h)⟩
      have hxL : (x : E) ∈ (L si).space := (hL si).2.1.symm.subset hxf
      exact (hGD si t ⟨x, hxL⟩ x.property).trans (nT t ⟨x, eiZ si hxf⟩ hx)
    have hgf : EqOn g f (frontier K.space) := by
      intro x hx
      have hxK : x ∈ K.space := (K.adC hK).isClosed.closure_eq ▸ hx.1
      exact (hG1 ⟨x, hxK⟩).symm.trans (oL 1 ⟨x, hxK⟩ hx)
    exact ⟨oL, hgf, fun x hx => hgf hx ▸ fq x hx⟩
  · rintro ⟨t, x⟩
    have hxT : (x : E) ∈ T.space := hTK.symm.subset x.property
    have hxC : (x : E) ∈ ⋃ s, (C s).space := by
      obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp hxT
      rw [du1] at hr
      obtain ⟨s, hs⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨s, convexHull_subset_space hs hxr⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hxC
    exact (abBx s t ⟨x, hs⟩ x.property).2.2
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK AbstractSimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCy
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : OpenPartialHomeomorph X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y)))
    (c : A.lJ.pZ.ConnectedComponent)
    {R C F T : Set X} (HC : (A.abX c).space ≃ₜ T)
    (hHC : ∀ z, (HC z : X) = g z)
    (hTF : T ⊆ F) (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    let J := A.abX c
    let L := J.lJ.toPreAbstractSimplicialComplex
    ∃ (aAI : ℕ) (number : J.vertices ↪ ℕ) (sigma : Triangle L → ZMod 2),
      Nat.card J.vertices + Nat.card (Triangle L) + 2 * aAI = Nat.card (Edge L) + 2 ∧
      ∀ t u : Triangle L, t ≠ u → ∀ s : Edge L,
        s.val ⊆ t.val → s.val ⊆ u.val →
        (sigma t + aqM number t.val s.val) +
          (sigma u + aqM number u.val s.val) = 1 := by
  classical
  let J := A.abX c
  let : Fintype J.vertices :=
    (J.asy (hA.subset (A.aqj c))).fintype
  obtain ⟨number, sigma, hcancel⟩ := abCz
    e hcover lV K A hAK hA g N hgi cW ac6 c HC hHC hTF hFU hloops
  have gbd : ∀ v : J.vertices,
      (J.aaQ {v.val}).lJ.pZ.Preconnected := by
    intro v
    rw [A.cVQ c v.property]
    exact ((A.aaQ {v.val}).bns
      (SimplicialComplex.cwM hA _)
      (abz v.val (A.aqj c v.property))).preconnected
  have heven := J.mVK
    (A.ehs c hpure) (by intro v; convert! gbd v)
    number sigma (by intro t u htu s hst hsu; convert! hcancel t u htu s hst hsu)
    (A.f8B c k9)
  obtain ⟨P, _, _, D, _, _, residual, _, _, hcount⟩ :=
    A.klW hA c hpure k9 abz
  have kF7 : Even (Nat.card J.vertices +
      Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) +
      Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex)) := by
    simpa only [Nat.card_eq_fintype_card] using heven
  have eCf : Nat.card J.vertices +
      Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) + residual.card =
      Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2 := by
    convert! hcount
  obtain ⟨k, hk⟩ := kF7
  have aVp : Even residual.card := by
    apply Nat.even_iff.mpr
    omega
  obtain ⟨aAI, fwK⟩ := aVp
  refine ⟨aAI, number, sigma, ?_, hcancel⟩
  omega
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.rd1
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (F : X → E) (hFc : Qe F)
    (hFi : InjOn F S)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target) :
    ∃ b : sphere (0 : V3) 1 ≃ₜ F '' S, b.f8 ∧
      ∀ x : sphere (0 : V3) 1, (b x : E) = F (s.map x) := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let m : sphere (0 : V3) 1 → E := fun x => F (s.parametrization x)
  have hmc : Qe m :=
    hFc.comp (continuous_subtype_val.comp s.parametrization.continuous)
  have hmi : Function.Injective m := by
    intro x y hxy
    apply s.parametrization.injective
    apply Subtype.ext
    exact hFi (s.parametrization x).property (s.parametrization y).property hxy
  let q := (hmc.isClosedEmbedding hmi).isEmbedding.toHomeomorph
  have himage : range m = F '' S := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨s.parametrization x, (s.parametrization x).property, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨s.parametrization.symm ⟨y, hy⟩, ?_⟩
      change F (s.parametrization (s.parametrization.symm ⟨y, hy⟩)) = F y
      rw [s.parametrization.apply_symm_apply]
  let b := q.trans (Homeomorph.setCongr himage)
  have hb (x : sphere (0 : V3) 1) : (b x : E) = F (s.map x) := by
    change F (s.parametrization x) = F (s.map x)
    rw [s.map_eq x]
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have hsK : e5 e s.map K.space := hKs.symm ▸ s.afd
  have hPL : fF (F ∘ s.map) (sphere (0 : V3) 1) := by
    simpa only [hKs] using hsK.aQN K hK hF
  exact ⟨b, ⟨F ∘ s.map, hPL, hb⟩, hb⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO
variable {X E ι κ : Type*} [Qb X]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
theorem abf7
    (q : κ → Qa X E)
    (hq : ∀ i j, (q i).symm.trans (q j) ∈ jz E)
    (i j : κ) (P : X → E)
    (hi : EqOn (q i) P (q i).source) (hj : EqOn (q j) P (q j).source)
    (x : ((q i).source ∩ (q j).source : Set X)) :
    a8o q hq i j x = 1 := by
  let H := (q i).symm.trans (q j)
  have hx : q i x ∈ H.source := by
    refine ⟨(q i).map_source x.property.1, ?_⟩
    change (q i).symm (q i x) ∈ (q j).source
    rw [(q i).left_inv x.property.1]
    exact x.property.2
  have heq : EqOn H (OpenPartialHomeomorph.refl E) H.source := by
    intro y hy
    change y ∈ (q i).target ∧ (q i).symm y ∈ (q j).source at hy
    change q j ((q i).symm y) = y
    rw [hj hy.2, ← hi ((q i).map_target hy.1), (q i).right_inv hy.1]
  exact (e3h H (OpenPartialHomeomorph.refl E)
    (hq i j) (jz E).id_mem hx (mem_univ _)
    H.open_source hx heq).trans (kkg ⟨q i x, mem_univ _⟩)
theorem abf6
    (q : κ → Qa X E)
    (hq : ∀ i j, (q i).symm.trans (q j) ∈ jz E)
    (base : ι → κ) (hcover : ∀ x : X, ∃ i, x ∈ (q (base i)).source)
    (abgb : ∀ i j (x : ((q (base i)).source ∩ (q (base j)).source : Set X)),
      a8o q hq (base i) (base j) x = 1) :
    ∃ label : ∀ j, LocallyConstant (q j).source buv,
      ∀ j k (x : X) (hj : x ∈ (q j).source) (hk : x ∈ (q k).source),
        (label k ⟨x, hk⟩).val =
          a8o q hq j k ⟨x, hj, hk⟩ * (label j ⟨x, hj⟩).val := by
  classical
  choose index hindex using hcover
  let f (j : κ) (x : (q j).source) : SignType :=
    a8o q hq (base (index x)) j ⟨x, hindex x, x.property⟩
  have hf (j : κ) (x : (q j).source) (i : ι) (hi : (x : X) ∈ (q (base i)).source) :
      f j x = a8o q hq (base i) j ⟨x, hi, x.property⟩ := by
    have h := iSn q hq (base (index x)) (base i) j
      x (hindex x) hi x.property
    rw [abgb, mul_one] at h
    exact h.symm
  have hc (j : κ) : Qe (f j) := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := index (x : X)
    let U : Set (q j).source := {z | (z : X) ∈ (q (base i)).source}
    have hU : IsOpen U := (q (base i)).open_source.preimage continuous_subtype_val
    have hxU : x ∈ U := hindex x
    let r : U → ((q (base i)).source ∩ (q j).source : Set X) :=
      fun z ↦ ⟨z.val, z.property, z.val.property⟩
    have hr : Qe r :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hlocal : Qe (fun z : U ↦ f j z.val) := by
      have heq : (fun z : U ↦ f j z.val) =
          a8o q hq (base i) j ∘ r := by
        funext z
        exact hf j z.val i z.property
      rw [heq]
      exact (kiO q hq (base i) j).continuous.comp hr
    exact (continuousOn_iff_continuous_domRestrict.mpr hlocal).continuousAt (hU.mem_nhds hxU)
  let label (j : κ) : LocallyConstant (q j).source buv :=
    ⟨fun x ↦ ⟨f j x, gUr q hq _ _ _⟩,
      (IsLocallyConstant.iff_continuous _).mpr ((hc j).subtype_mk _)⟩
  refine ⟨label, ?_⟩
  intro j k x hj hk
  exact (iSn q hq (base (index x)) j k
    x (hindex x) hj hk).symm
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Q ×ˢ I : Set (V2 × ℝ))
variable {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem kj2 {T : Set E} (c : Cyl ≃ₜ T) (hc : c.f8)
    (v : I) :
    ∃ (B : Set E) (gamma : Q ≃ₜ B), gamma.f8 ∧ B ⊆ T ∧
      (∀ u : Q, (gamma u : E) = c ⟨(u, v), u.property, v.property⟩) ∧
      ∀ x : Cyl, (c x : E) ∈ B ↔ x.val.2 = v := by
  obtain ⟨F, hF, hFv⟩ := hc
  let a : V2 →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 (v : ℝ))
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  have ha : fF a Q :=
    ⟨K, hK, hKs, K.wY a⟩
  have aFg : MapsTo a Q Cyl := fun _ hu ↦ ⟨hu, v.property⟩
  have hFa : fF (F ∘ a) Q := hF.comp ha aFg
  have hFi : InjOn (F ∘ a) Q := by
    intro u hu w hw h
    have heq : c ⟨(u, v), hu, v.property⟩ = c ⟨(w, v), hw, v.property⟩ :=
      Subtype.ext ((hFv ⟨(u, v), hu, v.property⟩).trans
        (h.trans (hFv ⟨(w, v), hw, v.property⟩).symm))
    exact congrArg (fun x : Cyl ↦ x.val.1) (c.injective heq)
  obtain ⟨gamma, kN, hvalue⟩ := hFa.akI hFi
  refine ⟨(F ∘ a) '' Q, gamma, kN, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    change F (u, v) ∈ T
    rw [← hFv ⟨(u, v), hu, v.property⟩]
    exact (c _).property
  · intro u
    exact (hvalue u).trans (hFv ⟨(u, v), u.property, v.property⟩).symm
  · intro x
    constructor
    · rintro ⟨u, hu, heq⟩
      have cZv : c ⟨(u, v), hu, v.property⟩ = c x :=
        Subtype.ext ((hFv _).trans heq)
      exact (congrArg (fun y : Cyl ↦ y.val.2) (c.injective cZv)).symm
    · intro hx
      refine ⟨x.val.1, x.property.1, ?_⟩
      have hx' : (⟨(x.val.1, v), x.property.1, v.property⟩ : Cyl) = x :=
        Subtype.ext (Prod.ext rfl hx.symm)
      exact (hFv _).symm.trans (congrArg (fun y : Cyl ↦ (c y : E)) hx')
theorem iS0 {A B : Set E}
    (a : Cyl ≃ₜ A) (b : Cyl ≃ₜ B) (ha : a.f8) (hb : b.f8)
    (hab : ∀ x : Cyl, (a x : E) ∈ B ↔ x.val.2 = 1)
    (hba : ∀ x : Cyl, (b x : E) ∈ A ↔ x.val.2 = -1) :
    ∃ q : Q ≃ₜ Q, q.f8 ∧ ∀ u : Q,
      (b ⟨(q u, -1), (q u).property, le_rfl, by norm_num⟩ : E) =
        a ⟨(u, 1), u.property, by norm_num, le_rfl⟩ := by
  obtain ⟨S, g, hg, hSA, hgv, hS⟩ := kj2 a ha ⟨1, by norm_num⟩
  obtain ⟨T, f, hf, hTB, hfv, hT⟩ := kj2 b hb ⟨-1, by norm_num⟩
  have hST : S = T := by
    apply Subset.antisymm
    · intro z hz
      let x := a.symm ⟨z, hSA hz⟩
      have hax : (a x : E) = z := congrArg Subtype.val (a.apply_symm_apply _)
      have hzB : z ∈ B := hax ▸ (hab x).mpr ((hS x).mp (hax.symm ▸ hz))
      let y := b.symm ⟨z, hzB⟩
      have hby : (b y : E) = z := congrArg Subtype.val (b.apply_symm_apply _)
      exact hby ▸ (hT y).mpr ((hba y).mp (hby.symm ▸ hSA hz))
    · intro z hz
      let y := b.symm ⟨z, hTB hz⟩
      have hby : (b y : E) = z := congrArg Subtype.val (b.apply_symm_apply _)
      have hzA : z ∈ A := hby ▸ (hba y).mpr ((hT y).mp (hby.symm ▸ hz))
      let x := a.symm ⟨z, hzA⟩
      have hax : (a x : E) = z := congrArg Subtype.val (a.apply_symm_apply _)
      exact hax ▸ (hS x).mpr ((hab x).mp (hax.symm ▸ hTB hz))
  let g' := g.trans (Homeomorph.setCongr hST)
  let q := g'.trans f.symm
  refine ⟨q, (hg.setCongr rfl hST).trans hf.symm, ?_⟩
  intro u
  exact (hfv (q u)).symm.trans
    ((congrArg Subtype.val (f.apply_symm_apply (g' u))).trans (hgv u))
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "P2" => (ℝ × ℝ)
theorem abd7
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} {L d u : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (hu : u ∈ Icc (-d) d) (c : m9 L d ≃ₜ T) (hc : c.f8) :
    ∃ (S : Set E) (gamma : Q2 ≃ₜ S), gamma.f8 ∧ Qf S ∧ S ⊆ T ∧
      ∀ p : m9 L d, (c p : E) ∈ S ↔ depth L p = u := by
  classical
  have hsize : 2 * u < L := by linarith [hu.2]
  obtain ⟨e, he, heb⟩ := (_root_.dO.brN hsize).aXz
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let f : Q2 → m9 L d := fun q ↦
    ⟨e.symm ⟨q, sphere_subset_closedBall q.property⟩, by
      rw [arO]
      have hb : (e.symm ⟨q, sphere_subset_closedBall q.property⟩ : P2) ∈
          frontier (_root_.dO.aeD L u) := by
        apply (heb _).mpr
        rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero]
        exact q.property
      rw [(_root_.dO.bey L u _).mp hb]
      exact hu⟩
  have hf : Qe f := by
    exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hfi : Function.Injective f := by
    intro q r hqr
    have hv : (e.symm ⟨q, sphere_subset_closedBall q.property⟩ : P2) =
        e.symm ⟨r, sphere_subset_closedBall r.property⟩ :=
      congrArg (fun x : m9 L d ↦ (x : P2)) hqr
    exact Subtype.ext (congrArg (fun x : closedBall (0 : V2) 1 ↦ (x : V2))
      (e.symm.injective (Subtype.ext hv)))
  have ahb (q : Q2) : depth L (f q : P2) = u := by
    apply (_root_.dO.bey L u _).mp
    apply (heb _).mpr
    rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero]
    exact q.property
  have hsur (p : m9 L d) (hp : depth L p = u) : ∃ q, f q = p := by
    have hpS : (p : P2) ∈ _root_.dO.aeD L u :=
      (_root_.dO.a0d L u _).mpr hp.ge
    have hb : (e ⟨p, hpS⟩ : V2) ∈ Q2 := by
      rw [← frontier_closedBall _ one_ne_zero]
      exact (heb _).mp ((_root_.dO.bey L u _).mpr hp)
    refine ⟨⟨e ⟨p, hpS⟩, hb⟩, Subtype.ext ?_⟩
    exact congrArg (fun x : _root_.dO.aeD L u ↦ (x : P2))
      (e.symm_apply_apply ⟨p, hpS⟩)
  let S : Set E := range (fun q ↦ (c (f q) : E))
  let g : Q2 → S := fun q ↦ ⟨c (f q), mem_range_self _⟩
  have hg : Qe g :=
    (continuous_subtype_val.comp (c.continuous.comp hf)).subtype_mk _
  have hgi : Function.Injective g := by
    intro q r hqr
    exact hfi (c.injective (Subtype.ext (congrArg (fun x : S ↦ (x : E)) hqr)))
  have hgs : Function.Surjective g := by
    rintro ⟨x, q, rfl⟩
    exact ⟨q, rfl⟩
  let gamma : Q2 ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg
  have hcompact : Qf S := isCompact_range (continuous_subtype_val.comp (c.continuous.comp hf))
  have hPL : gamma.f8 := by
    obtain ⟨a, ha, hav⟩ := he.symm
    obtain ⟨b, hb, hbv⟩ := hc
    obtain ⟨R, hR, hRs⟩ := a2d (ι := Fin 2)
    have haQ : fF a Q2 := hRs ▸
      ha.restrict R hR (hRs.symm ▸ sphere_subset_closedBall)
    have hmap : MapsTo a Q2 (m9 L d) := by
      intro q hq
      rw [← hav ⟨q, sphere_subset_closedBall hq⟩]
      exact (f ⟨q, hq⟩).property
    refine ⟨b ∘ a, hb.comp haQ hmap, ?_⟩
    intro q
    change (c (f q) : E) = b (a q)
    rw [hbv (f q)]
    exact congrArg b (hav ⟨q, sphere_subset_closedBall q.property⟩)
  refine ⟨S, gamma, hPL, hcompact, ?_, ?_⟩
  · rintro x ⟨q, rfl⟩
    exact (c (f q)).property
  · intro p
    constructor
    · rintro ⟨q, hq⟩
      have hqp : f q = p := c.injective (Subtype.ext hq)
      exact hqp ▸ ahb q
    · intro hp
      obtain ⟨q, rfl⟩ := hsur p hp
      exact mem_range_self _
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem abbk
    {E X : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {f g : E → X} {S T : Set E} (M : asJ f S) (i : M.Index)
    (htrace : aac f S ∩ T = M.pieces i)
    (lU : M.pieces i ⊆ interior T)
    (hnew : aac g S = aac f (S \ interior T)) :
    Nat.card (ConnectedComponents (aac g S)) <
      Nat.card (ConnectedComponents (aac f S)) := by
  let K := S \ interior T
  have hi : Disjoint (M.pieces i) K := by
    apply disjoint_left.mpr
    exact fun x hx hk ↦ hk.2 (lU hx)
  have oL : ∀ k, M.pieces k ⊆ K ∨ Disjoint (M.pieces k) K := by
    intro k
    by_cases hki : k = i
    · subst k
      exact Or.inr hi
    · apply Or.inl
      intro x hx
      refine ⟨M.e2O k hx, ?_⟩
      intro ht
      exact disjoint_left.mp (M.disjoint hki) hx
        (htrace.subset ⟨M.aDw k hx, interior_subset ht⟩)
  have a3i : ¬ M.pieces i ⊆ K := by
    intro h
    obtain ⟨x, hx⟩ := (M.cwY i).nonempty
    exact disjoint_left.mp hi hx (h hx)
  have eU1 : aac g S =
      (Subtype.val : K → E) '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} := by
    rw [hnew]
    ext x
    constructor
    · rintro ⟨hx, y, hy, hxy, hne⟩
      exact ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, hxy, hne⟩, rfl⟩
    · rintro ⟨x, ⟨y, hxy, hne⟩, rfl⟩
      exact ⟨x.property, y, y.property, hxy, hne⟩
  exact M.kjc sdiff_subset oL Subtype.val Subtype.val_injective
    continuous_subtype_val eU1 i a3i
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem asJ.mUB
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (old : asJ f Q.space) (hf : e5 e f Q.space)
    (he : j3 e R)
    (mD : ∀ x ∈ Q.space, ∀ y ∈ Q.space, x ≠ y → f x = f y →
      Nonempty (arZ e f Q.space R x y))
    (i : old.Index)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ (s : Finset (f '' old.pieces i)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (B : f '' old.pieces i → Qa X V3),
      Qf C ∧ f '' old.pieces i ⊆ interior C ∧ C ⊆ W ∧ Qe F ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧ A ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' C ∧ A.space = (F ∘ f) '' old.pieces i ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z ↦ (g z : X)) K.space ∧
      fF (F ∘ f) (old.pieces i) ∧
      (∀ y, (y : X) ∈ (B y).source ∧ (B y).source ⊆ W ∧
        (∀ k, (e k).symm.trans (B y) ∈ jz V3) ∧
        ∀ z ∈ (B y).source,
          z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      (∀ p ∈ A.vertices, ∃ y : f '' old.pieces i,
        MapsTo (fun z ↦ (g z : X)) (K.jZ p).space (B y).source ∧
        (K.jZ p).n9 (fun z ↦ B y (g z))) ∧
      (∀ z : f '' old.pieces i, ∃ (x y : E) (D : arZ e f Q.space R x y),
        f x = z ∧ (B z : X → V3) = D.chart ∧ (B z).source ⊆ D.chart.source) ∧
      ∃ (S : SimplicialComplex ℝ (s → ℝ × V3)) (T : SimplicialComplex ℝ E),
        S ≤ K ∧ (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ S.vertices) → t ∈ S.faces) ∧
        T.faces.Finite ∧ T.space = Q.space ∩ f ⁻¹' C ∧
        fF (F ∘ f) T.space ∧
        S.space = (F ∘ f) '' T.space := by
  classical
  let P := (old.polygon i).aSn (old.model i).2.1
  have hP : P.faces.Finite := (old.polygon i).bew (old.model i).2.1
  have hPs : P.space = old.pieces i := (old.polygon i).a69 (old.model i).2.1
  obtain ⟨O, B, hO, hAO, hOW, _, hB⟩ := old.mUC hf mD i hW hAW
  have hPD : P.space ⊆ Q.space := fun x hx ↦ (old.aDw i (hPs ▸ hx)).1
  have hAc : Qf (f '' old.pieces i) := (old.f9f i).image_of_continuousOn
    (hf.continuousOn.mono (fun x hx ↦ (old.aDw i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.cwY i).nonempty.image f
  let sources (b : Bool) := if b then Q else P
  have mUD (b : Bool) : (sources b).faces.Finite := by
    cases b <;> assumption
  have duo (b : Bool) : e5 e f (sources b).space := by
    cases b
    · exact hf.restrict_finite P hP hPD
    · exact hf
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, _, hsep, hK0,
      hJ, aGr, _, _, bQh, hT, hH0, _, hg, abw, _⟩ :=
    iTf he hAc hAn hO hAO (fun _ : Bool ↦ E)
      sources mUD (fun _ ↦ f) duo
  have htrace : K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) =
      F '' (f '' old.pieces i) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, hgz, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxC : x ∈ C := interior_subset (hAC hx)
      have hxK : F x ∈ K0.space := aGr.symm ▸ mem_image_of_mem F hxC
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hxC⟩)
      change (g (F x) : X) ∈ f '' old.pieces i
      rw [hv]
      exact hx
  have hJa : (J (.inr false)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [bQh, htrace, show (sources false).space = P.space from rfl, hPs]
    congr 1
    exact inter_eq_right.mpr (fun x hx ↦ interior_subset (hAC hx))
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJK (j : Sum Bool Bool) : (J j).space ⊆ K0.space :=
    SimplicialComplex.zV (hJ j).1
  obtain ⟨K, M, hK, asp, hM, ac6⟩ := f5W
    e he.compatible he.cover K0 hK0 abw hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr false) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have b0B : (T false).space = old.pieces i := by
    rw [(hT false).2.1, show (sources false).space = P.space from rfl, hPs]
    apply inter_eq_left.mpr
    intro x hx
    change f x ∈ C
    exact interior_subset (hAC ⟨x, hx, rfl⟩)
  have hAs : (M (.inr false)).space = (F ∘ f) '' old.pieces i := by
    rw [(hM (.inr false)).2.1, hJa, htrace, image_comp]
  have hFf : fF (F ∘ f) (old.pieces i) := by
    simpa only [b0B] using (hT false).2.2.1
  refine ⟨s, F, C, K, M (.inr false), H, g, B, hC, hAC, hCO.trans hOW, hFc, hsep,
    hK, (hM (.inr false)).1, (hM (.inr false)).2.2, asp.aaN.trans aGr,
    hAs, hH0, (fun z ↦ hg ⟨z, asp.aaN.subset z.property⟩),
    asp.aaN.symm ▸ abw, hFf, ?_, ?_, fun z => (hB z).2.2.2.2, ?_⟩
  · intro y
    exact ⟨(hB y).1, (hB y).2.1.trans hOW, (hB y).2.2.1, (hB y).2.2.2.1⟩
  · intro p hp
    obtain ⟨q, hq⟩ := ac6 p hp
    exact ⟨⟨g q, q.property.2⟩, hq⟩
  · refine ⟨M (.inr true), T true, (hM (.inr true)).1, (hM (.inr true)).2.2,
      (hT true).1, ?_, (hT true).2.2.1, ?_⟩
    · simpa only [sources, if_true] using (hT true).2.1
    · exact (hM (.inr true)).2.1.trans (hT true).2.2.2.symm
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem mUW
    {X : Type*} {L d α β : ℝ} (hL : 0 < L) (hd : 0 < d) (hab : α < β)
    (τ : C3 → X)
    (abD : ∀ x ∈ oN ×ˢ Icc α β,
      ∀ y ∈ oN ×ˢ Icc α β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = α ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = α))) :
    ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      (τ ∘ b3z L d α β) z =
        (τ ∘ b3z L d α β) w ↔
      z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
  intro z hz w hw
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (β - α) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  have hcp : ((β - α) / (4 * L)) * (4 * L) = β - α := div_mul_cancel₀ _ hp.ne'
  have hxy : (b3z L d α β z).1 =
      (b3z L d α β w).1 ↔ z.1 = w.1 := by
    change cLG (d⁻¹ • z.1) =
      cLG (d⁻¹ • w.1) ↔ _
    exact cLG.injective.eq_iff.trans
      (smul_right_injective _ (inv_ne_zero hd.ne')).eq_iff
  have htime (s t : ℝ) :
      α + ((β - α) / (4 * L)) * s = α + ((β - α) / (4 * L)) * t ↔ s = t :=
    add_left_cancel_iff.trans (mul_right_inj' hc.ne')
  have hstart (s : ℝ) : α + ((β - α) / (4 * L)) * s = α ↔ s = 0 := by
    simpa only [mul_zero, add_zero] using htime s 0
  have j6 (s : ℝ) : α + ((β - α) / (4 * L)) * s = β ↔ s = 4 * L := by
    have h := htime s (4 * L)
    simpa only [hcp, add_sub_cancel] using h
  rw [Function.comp_apply, Function.comp_apply,
    abD _ (e25 hL hd hab hz)
      _ (e25 hL hd hab hw), hxy,
    AddCircle.coR hz.2 hw.2]
  change z.1 = w.1 ∧
    ((α + ((β - α) / (4 * L)) * z.2 = α + ((β - α) / (4 * L)) * w.2) ∨
      (α + ((β - α) / (4 * L)) * z.2 = α ∧
        α + ((β - α) / (4 * L)) * w.2 = β) ∨
      (α + ((β - α) / (4 * L)) * z.2 = β ∧
        α + ((β - α) / (4 * L)) * w.2 = α)) ↔ _
  rw [htime, hstart, j6, j6, hstart]
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem q9s
    {E : Type*} [Qb E] {B C J : Set E}
    {α β γ δ : ℝ} (u : Icc α β) (v : Icc γ δ)
    (left : ↥(oN ×ˢ Icc α β) ≃ₜ B)
    (right : ↥(oN ×ˢ Icc γ δ) ≃ₜ C)
    (G : oN ≃ₜ J) (closing : oN ≃ₜ oN)
    (kS : B ∩ C = J)
    (hl : ∀ x : oN,
      (left ⟨(x, u), x.property, u.property⟩ : E) = G (closing x))
    (hr : ∀ x : oN,
      (right ⟨(x, v), x.property, v.property⟩ : E) = G x)
    (x : ↥(oN ×ˢ Icc α β)) (y : ↥(oN ×ˢ Icc γ δ)) :
    (left x : E) = right y ↔
      (x : P2 × ℝ).2 = u ∧ (y : P2 × ℝ).2 = v ∧
      (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1 := by
  have hlJ : (left x : E) ∈ J ↔ (x : P2 × ℝ).2 = u :=
    f9u u.property left (closing.trans G) hl x
  have hrJ : (right y : E) ∈ J ↔ (y : P2 × ℝ).2 = v :=
    f9u v.property right G hr y
  have eDb (hx : (x : P2 × ℝ).2 = u) : x =
      ⟨((x : P2 × ℝ).1, u),
        x.property.1, u.property⟩ := Subtype.ext (Prod.ext rfl hx)
  have eDc (hy : (y : P2 × ℝ).2 = v) : y =
      ⟨((y : P2 × ℝ).1, v),
        y.property.1, v.property⟩ := Subtype.ext (Prod.ext rfl hy)
  constructor
  · intro hxy
    have hx : (x : P2 × ℝ).2 = u := hlJ.mp
      (kS ▸ ⟨(left x).property, hxy.symm ▸ (right y).property⟩)
    have hy : (y : P2 × ℝ).2 = v := hrJ.mp
      (kS ▸ ⟨hxy ▸ (left x).property, (right y).property⟩)
    refine ⟨hx, hy, ?_⟩
    have hleft := hl ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := hr ⟨(y : P2 × ℝ).1, y.property.1⟩
    rw [← eDb hx] at hleft
    rw [← eDc hy] at hright
    exact congrArg Subtype.val (G.injective (Subtype.ext
      (hleft.symm.trans (hxy.trans hright))))
  · rintro ⟨hx, hy, jU⟩
    have hleft := hl ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := hr ⟨(y : P2 × ℝ).1, y.property.1⟩
    rw [← eDb hx] at hleft
    rw [← eDc hy] at hright
    exact hleft.trans ((congrArg (fun p : oN ↦ (G p : E))
      (Subtype.ext jU)).trans hright.symm)
end PoincareMT.aY.dO
end
section
open Set unitInterval
namespace Geometry.aCl
theorem mHk {E X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : aCl J.space P ε)
    (Q : Qa E X) (hJQ : J.space ⊆ Q.source)
    (e : ι → Qa X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ jz E)
    (t : I) (F : X ≃ₜ X)
    (hFQ : EqOn F (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target)
    (ayo : EqOn F id (Q '' J.space)ᶜ) :
    (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz E) ∧
    (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz E) := by
  have hfix : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have dZm : EqOn (H.map t).symm id J.spaceᶜ := by
    intro x hx
    apply (H.map t).injective
    change H.map t ((H.map t).symm x) = H.map t x
    rw [(H.map t).apply_symm_apply, hfix hx]
    rfl
  have apQ := H.abhm t
  have abhB : (H.map t).symm.toOpenPartialHomeomorph ∈
      jz E := (jz E).symm apQ
  have hinv := Q.q8J (H.map t) F hJQ hfix hFQ ayo
  constructor
  · intro i j
    exact Q.eZ2
      (e i).symm (e j).symm (H.map t) F (J.adC hJ) hJQ
      hfix hFQ ayo apQ (hQ i) (hQ j) (he i j)
  · intro i j
    exact Q.eZ2
      (e i).symm (e j).symm (H.map t).symm F.symm
      (J.adC hJ) hJQ dZm hinv.1 hinv.2 abhB
      (hQ i) (hQ j) (he i j)
end Geometry.aCl
end
section
open Set Topology
namespace OpenPartialHomeomorph
theorem abhk {T E X : Type*}
    [Qb T] [Qb E] [Qb X] [T2Space X]
    (Q : Qa E X) (H : T → E ≃ₜ E)
    {K : Set E} (hK : Qf K) (hKS : K ⊆ Q.source)
    (hfix : ∀ t, EqOn (H t) id Kᶜ)
    (hH : Qe (fun p : T × E => H p.1 p.2))
    (aNc : Qe (fun p : T × E => (H p.1).symm p.2)) :
    ∃ G : T → X ≃ₜ X,
      Qe (fun p : T × X => G p.1 p.2) ∧
      Qe (fun p : T × X => (G p.1).symm p.2) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' K)ᶜ) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' K)ᶜ) := by
  classical
  choose G hGQ anQ using fun t =>
    Q.efT (H t) hK hKS (hfix t)
  have yQ (t : T) :=
    Q.q8J (H t) (G t) hKS (hfix t) (hGQ t) (anQ t)
  have hcompact : Qf (Q '' K) :=
    hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)
  have aox (A : T → E ≃ₜ E) (B : T → X ≃ₜ X)
      (hA : Qe (fun p : T × E => A p.1 p.2))
      (f99 : ∀ t, EqOn (A t) id Kᶜ)
      (hBQ : ∀ t, EqOn (B t)
        (Q.symm.trans ((A t).toOpenPartialHomeomorph.trans Q)) Q.target)
      (de3 : ∀ t, EqOn (B t) id (Q '' K)ᶜ) :
      Qe (fun p : T × X => B p.1 p.2) := by
    have hsource (t : T) : MapsTo (A t) Q.source Q.source := by
      intro x hx
      by_contra hn
      have cdc : A t x ∉ K := fun h => hn (hKS h)
      have he : A t x = x := (A t).injective (f99 t cdc)
      exact hn (he.symm ▸ hx)
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p.2 ∈ Q.target
    · have hinner : ContinuousAt (fun z : T × X => A z.1 (Q.symm z.2)) p :=
        hA.continuousAt.comp (continuous_fst.continuousAt.prodMk
          ((Q.continuousAt_symm hp).comp continuous_snd.continuousAt))
      have jU : ContinuousAt (fun z : T × X => Q (A z.1 (Q.symm z.2))) p :=
        ContinuousAt.comp (f := fun z : T × X => A z.1 (Q.symm z.2)) (x := p)
          (Q.continuousAt (hsource p.1 (Q.map_target hp))) hinner
      apply jU.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (Q.open_target.mem_nhds hp)] with z hz
      exact hBQ z.1 hz
    · have aKQ : p.2 ∈ (Q '' K)ᶜ := by
        rintro ⟨x, hx, hxp⟩
        exact hp (hxp ▸ Q.map_source (hKS hx))
      apply continuous_snd.continuousAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (hcompact.isClosed.isOpen_compl.mem_nhds aKQ)] with z hz
      exact de3 z.1 hz
  have dZm (t : T) : EqOn (H t).symm id Kᶜ := by
    intro x hx
    apply (H t).injective
    change H t ((H t).symm x) = H t x
    rw [(H t).apply_symm_apply, hfix t hx]
    rfl
  exact ⟨G, aox H G hH hfix hGQ anQ,
    aox (fun t => (H t).symm) (fun t => (G t).symm) aNc dZm
      (fun t => (yQ t).1) (fun t => (yQ t).2),
    hGQ, anQ, fun t => (yQ t).1, fun t => (yQ t).2⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace PoincareMT.aY.dO
private theorem q3D
    {E F : Type*} [Qb E] [Qb F] {S : Set F} {B C J : Set E}
    {α β γ δ : ℝ} (u : Icc α β) (v : Icc γ δ)
    (left : ↥(S ×ˢ Icc α β) ≃ₜ B) (right : ↥(S ×ˢ Icc γ δ) ≃ₜ C)
    (G : S ≃ₜ J) (closing : S ≃ₜ S) (kS : B ∩ C = J)
    (hl : ∀ x : S, (left ⟨(x, u), x.property, u.property⟩ : E) = G (closing x))
    (hr : ∀ x : S, (right ⟨(x, v), x.property, v.property⟩ : E) = G x)
    (x : ↥(S ×ˢ Icc α β)) (y : ↥(S ×ˢ Icc γ δ)) :
    (left x : E) = right y ↔
      (x : F × ℝ).2 = u ∧ (y : F × ℝ).2 = v ∧
      (closing ⟨(x : F × ℝ).1, x.property.1⟩ : F) = (y : F × ℝ).1 := by
  constructor
  · intro hxy
    let z : J := ⟨left x, kS ▸ ⟨(left x).property, hxy.symm ▸ (right y).property⟩⟩
    let a := closing.symm (G.symm z)
    let b := G.symm z
    have hx : x = ⟨(a, u), a.property, u.property⟩ := by
      apply left.injective
      apply Subtype.ext
      rw [hl]
      exact (congrArg Subtype.val (by simp only [a, closing.apply_symm_apply,
        G.apply_symm_apply] : G (closing a) = z)).symm
    have hy : y = ⟨(b, v), b.property, v.property⟩ := by
      apply right.injective
      apply Subtype.ext
      rw [hr]
      exact hxy.symm.trans (congrArg Subtype.val (G.apply_symm_apply z)).symm
    rw [hx, hy]
    exact ⟨rfl, rfl, congrArg Subtype.val (closing.apply_symm_apply b)⟩
  · rintro ⟨hx, hy, jU⟩
    have eDb : x = ⟨((x : F × ℝ).1, u), x.property.1, u.property⟩ :=
      Subtype.ext (Prod.ext rfl hx)
    have eDc : y = ⟨((y : F × ℝ).1, v), y.property.1, v.property⟩ :=
      Subtype.ext (Prod.ext rfl hy)
    have hleft := hl ⟨(x : F × ℝ).1, x.property.1⟩
    have hright := hr ⟨(y : F × ℝ).1, y.property.1⟩
    rw [← eDb] at hleft
    rw [← eDc] at hright
    exact hleft.trans ((congrArg (fun z : S ↦ (G z : E))
      (Subtype.ext jU)).trans hright.symm)
private theorem aa8t
    {E F : Type*} [Qc E] [Qd ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F] (S : Set F)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : Qh t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, S ≃ₜ J e)
    (map : ∀ i, ↥(S ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (j4 : ∀ (e : Fin (n + 1)) (x : S),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (jG : ∀ (e : Fin (n + 1)) (x : S),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x) :
    ∃ τ : F × ℝ → E,
      fF τ (S ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ i (x : ↥(S ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (S ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) = ⋃ i, B i := by
  classical
  let block := fun i : Fin (n + 2) ↦ S ×ˢ Icc (t i.castSucc) (t i.succ)
  have hagree (i j : Fin (n + 2)) (x : F × ℝ) (hi : x ∈ block i) (hj : x ∈ block j) :
      (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    suffices aj4 : ∀ i j : Fin (n + 2), i < j → ∀ x : F × ℝ,
        ∀ hi : x ∈ block i, ∀ hj : x ∈ block j, (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact aj4 i j hij x hi hj
      · rfl
      · exact (aj4 j i hji x hj hi).symm
    intro i j hij x hi hj
    have hnext : i.val + 1 = j.val := by
      by_contra hne
      have hlt : t i.succ < t j.castSucc := ht (by change i.val + 1 < j.val; omega)
      exact (not_lt_of_ge (hi.2.2.trans' hj.2.1)) hlt
    obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 1), e.castSucc = i ∧ e.succ = j := by
      exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
    subst i
    subst j
    have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
    have hx : x.2 = t e.castSucc.succ := le_antisymm hi.2.2 (htime ▸ hj.2.1)
    let y : S := ⟨x.1, hi.1⟩
    have hleft : (⟨x, hi⟩ : block e.castSucc) =
        ⟨(y, t e.castSucc.succ), y.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl hx)
    have hright : (⟨x, hj⟩ : block e.succ) =
        ⟨(y, t e.succ.castSucc), y.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ :=
      Subtype.ext (Prod.ext rfl (hx.trans (congrArg t htime)))
    rw [hleft, hright, j4, jG]
  let τ : F × ℝ → E := fun x ↦ if hx : x ∈ ⋃ i, block i then
    map (mem_iUnion.mp hx).choose ⟨x, (mem_iUnion.mp hx).choose_spec⟩ else 0
  have hval (i : Fin (n + 2)) (x : block i) : τ x = map i x := by
    have hx : (x : F × ℝ) ∈ ⋃ i, block i := mem_iUnion.mpr ⟨i, x.property⟩
    dsimp only [τ]
    rw [dif_pos hx]
    exact hagree _ i x _ x.property
  have hPL (i : Fin (n + 2)) : fF τ (block i) := by
    obtain ⟨g, hg, ag6⟩ := hmap i
    exact hg.congr (fun x hx ↦ (ag6 ⟨x, hx⟩).symm.trans (hval i ⟨x, hx⟩).symm)
  have hsource : (⋃ i, block i) = S ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1, (ht.monotone (Fin.zero_le _)).trans hi.2.1,
        hi.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hx
      obtain ⟨i, hi⟩ := ht.monotone.bpv hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨τ, hsource ▸ fF.iUnion hPL, hval, ?_⟩
  rw [← hsource]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hval i ⟨x, hi⟩]
    exact mem_iUnion.mpr ⟨i, (map i ⟨x, hi⟩).property⟩
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let x := (map i).symm ⟨y, hi⟩
    exact ⟨x, mem_iUnion.mpr ⟨i, x.property⟩,
      (hval i x).trans (congrArg Subtype.val ((map i).apply_symm_apply ⟨y, hi⟩))⟩
private theorem aa8u
    {E F : Type*} [Qc E] [Qd ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F] (S : Set F)
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : Qh t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, S ≃ₜ J e)
    (map : ∀ i, ↥(S ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (kS : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (j4 : ∀ (e : Fin (n + 2)) (x : S),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (jG : ∀ (e : Fin (n + 2)) (x : S),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x)
    (bJ5 : Set E) (cda : S ≃ₜ bJ5)
    (closing : S ≃ₜ S)
    (lZ : B 0 ∩ B (Fin.last (n + 2)) = bJ5)
    (fO : ∀ x : S,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) =
          cda (closing x))
    (hlast : ∀ x : S,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = cda x)
    (acH : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ τ : F × ℝ → E,
      fF τ (S ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(S ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (S ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(S ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : F × ℝ).2 = t 0 ∧ (y : F × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(x : F × ℝ).1, x.property.1⟩ : F) = (y : F × ℝ).1) ∨
          ((y : F × ℝ).2 = t 0 ∧ (x : F × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(y : F × ℝ).1, y.property.1⟩ : F) = (x : F × ℝ).1) := by
  obtain ⟨τ, hτ, hval, himage⟩ := aa8t S t ht B J G map hmap j4 jG
  let block := fun i : Fin (n + 3) ↦ S ×ˢ Icc (t i.castSucc) (t i.succ)
  have aj4 (i j : Fin (n + 3)) (hij : i < j) (x : block i) (y : block j)
      (hxy : (map i x : E) = map j y) :
      (x : F × ℝ) = y ∨
        ((x : F × ℝ).2 = t 0 ∧ (y : F × ℝ).2 = t (Fin.last (n + 3)) ∧
          (closing ⟨(x : F × ℝ).1, x.property.1⟩ : F) = (y : F × ℝ).1) := by
    by_cases hnext : i.val + 1 = j.val
    · obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 2), e.castSucc = i ∧ e.succ = j := by
        exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
      subst i
      subst j
      have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have h := (q3D
        ⟨t e.castSucc.succ, (ht Fin.castSucc_lt_succ).le, le_rfl⟩
        ⟨t e.succ.castSucc, le_rfl, (ht Fin.castSucc_lt_succ).le⟩
        (map e.castSucc) (map e.succ) (G e) (Homeomorph.refl _)
        (kS e) (j4 e) (jG e) x y).mp hxy
      exact Or.inl (Prod.ext h.2.2 (h.1.trans ((congrArg t htime).trans h.2.1.symm)))
    · by_cases cfU : i = 0 ∧ j = Fin.last (n + 2)
      · obtain ⟨rfl, rfl⟩ := cfU
        exact Or.inr ((q3D
          ⟨t 0, le_rfl, (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
            change (0 : ℕ) < 1; omega)).le⟩
          ⟨t (Fin.last (n + 3)), (ht Fin.castSucc_lt_succ).le, le_rfl⟩
          (map 0) (map (Fin.last (n + 2))) cda closing lZ fO hlast x y).mp hxy)
      · have o8 : i.val + 1 < j.val := by omega
        exact (disjoint_left.mp (acH i j o8 cfU) (map i x).property
          (hxy.symm ▸ (map j y).property)).elim
  have mSW (x : S) : τ (x, t 0) = cda (closing x) :=
    (hval 0 ⟨(x, t 0), x.property, le_rfl,
      (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
        change (0 : ℕ) < 1; omega)).le⟩).trans (fO x)
  have mSX (x : S) : τ (x, t (Fin.last (n + 3))) = cda x :=
    (hval (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
      (ht Fin.castSucc_lt_succ).le, le_rfl⟩).trans (hlast x)
  have bzc (x y : ↥(S ×ˢ Icc (t 0) (t (Fin.last (n + 3)))))
      (hx : (x : F × ℝ).2 = t 0) (hy : (y : F × ℝ).2 = t (Fin.last (n + 3)))
      (jU : (closing ⟨(x : F × ℝ).1, x.property.1⟩ : F) = (y : F × ℝ).1) :
      τ x = τ y := by
    have hleft := mSW ⟨(x : F × ℝ).1, x.property.1⟩
    have hright := mSX ⟨(y : F × ℝ).1, y.property.1⟩
    have eDb : (x : F × ℝ) = ((x : F × ℝ).1, t 0) := Prod.ext rfl hx
    have eDc : (y : F × ℝ) = ((y : F × ℝ).1, t (Fin.last (n + 3))) := Prod.ext rfl hy
    rw [← eDb] at hleft
    rw [← eDc] at hright
    exact hleft.trans ((congrArg (fun z : S ↦ (cda z : E))
      (Subtype.ext jU)).trans hright.symm)
  refine ⟨τ, hτ, hval, himage, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨i, hi⟩ := ht.monotone.bpv x.property.2
    obtain ⟨j, hj⟩ := ht.monotone.bpv y.property.2
    let xi : block i := ⟨x, x.property.1, hi⟩
    let yj : block j := ⟨y, y.property.1, hj⟩
    have heq : (map i xi : E) = map j yj :=
      (hval i xi).symm.trans (hxy.trans (hval j yj))
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases aj4 i j hij xi yj heq with aap | cfU
      · exact Or.inl (Subtype.ext aap)
      · exact Or.inr (Or.inl cfU)
    · have aap : xi = yj := (map i).injective (Subtype.ext heq)
      exact Or.inl (Subtype.ext (congrArg (fun z : block i ↦ (z : F × ℝ)) aap))
    · rcases aj4 j i hji yj xi heq.symm with aap | cfU
      · exact Or.inl (Subtype.ext aap.symm)
      · exact Or.inr (Or.inr cfU)
  · rintro (rfl | ⟨hx, hy, jU⟩ | ⟨hy, hx, jU⟩)
    · rfl
    · exact bzc x y hx hy jU
    · exact (bzc y x hy hx jU).symm
local notation "P2" => (ℝ × ℝ)
private theorem aa8v
    {E : Type*} [Qc E] [Qd ℝ E]
    {B : Set E} (map : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ B)
    (hmap : map.f8) (a : ℝ) :
    ∃ shifted : ↥(alP 0 ×ˢ Icc a (a + 1)) ≃ₜ B,
      shifted.f8 ∧ ∀ x,
        (shifted x : E) = map ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - a),
          x.property.1, by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
  let shift : (P2 × ℝ) →ᴬ[ℝ] (P2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.prod
      ((ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (P2 × ℝ) a)
  have hval (x : P2 × ℝ) : shift x = (x.1, x.2 + a) := rfl
  have hinj : Function.Injective shift := by
    intro x y h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    exact Prod.ext h0 (add_right_cancel h1)
  have himage : shift '' (alP 0 ×ˢ Icc (0 : ℝ) 1) =
      alP 0 ×ˢ Icc a (a + 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, by change a ≤ y.2 + a; linarith [hy.2.1],
        by change y.2 + a ≤ a + 1; linarith [hy.2.2]⟩
    · intro hx
      refine ⟨(x.1, x.2 - a), ⟨hx.1, ?_, ?_⟩, ?_⟩
      · linarith [hx.2.1]
      · linarith [hx.2.2]
      · simp [hval]
  have hmap' := hmap
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hmap'
  have hshift : fF shift (alP 0 ×ˢ Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY shift⟩
  have he := hshift.akI hinj.injOn
  rw [himage] at he
  obtain ⟨e, he, heval⟩ := he
  refine ⟨e.symm.trans map, he.symm.trans hmap, ?_⟩
  intro x
  apply congrArg (fun z ↦ (map z : E))
  apply Subtype.ext
  have hv := heval (e.symm x)
  rw [e.apply_symm_apply] at hv
  have hv0 := congrArg Prod.fst hv
  have hv1 := congrArg Prod.snd hv
  refine Prod.ext hv0.symm ?_
  change (e.symm x : P2 × ℝ).2 = x.val.2 - a
  change x.val.2 = (e.symm x : P2 × ℝ).2 + a at hv1
  linarith
theorem q3v
    {E : Type*} [Qc E] [Qd ℝ E] {n : ℕ}
    (B J : Fin (n + 3) → Set E) (G : ∀ i, alP 0 ≃ₜ J i)
    (map : ∀ i, ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (jG : ∀ i (x : alP 0),
      (map i ⟨(x, 0), x.property, le_rfl, zero_le_one⟩ : E) =
        G ((finRotate (n + 3)).symm i) x)
    (j4 : ∀ i (x : alP 0),
      (map i ⟨(x, 1), x.property, zero_le_one, le_rfl⟩ : E) = G i x)
    (kS : ∀ i : Fin (n + 2), B i.castSucc ∩ B i.succ = J i.castSucc)
    (lZ : B 0 ∩ B (Fin.last (n + 2)) = J (Fin.last (n + 2)))
    (acH : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ sigma : P2 × ℝ → E,
      fF sigma (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) = ⋃ i, B i ∧
      (∀ i (x : ↥(alP 0 ×ˢ Icc (i.val : ℝ) (i.val + 1))),
        sigma x = map i ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - i.val), x.property.1,
          by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩) ∧
      ∀ x y : ↥(alP 0 ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : P2 × ℝ).2 = 0 ∧ (y : P2 × ℝ).2 = n + 3 ∧
            (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = 0 ∧ (x : P2 × ℝ).2 = n + 3 ∧
            (y : P2 × ℝ).1 = (x : P2 × ℝ).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun i ↦ i.val
  have ht : Qh t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have aeH (i : Fin (n + 2)) : (finRotate (n + 3)).symm i.succ = i.castSucc := by
    apply (Equiv.symm_apply_eq _).mpr
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hh
      omega
  have fO : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  have hshift (i : Fin (n + 3)) :
      ∃ shifted : ↥(alP 0 ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i,
        shifted.f8 ∧ ∀ x,
          (shifted x : E) = map i
            ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - (i.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨shifted, hPL, hvalue⟩ := aa8v (map i) (hmap i) i.val
    have hs : alP 0 ×ˢ Icc (i.val : ℝ) (i.val + 1) =
        alP 0 ×ˢ Icc (t i.castSucc) (t i.succ) := by simp [t]
    refine ⟨(Homeomorph.setCongr hs.symm).trans
      (shifted.trans (Homeomorph.setCongr rfl)), hPL.setCongr hs rfl, ?_⟩
    intro x
    exact hvalue ⟨x, hs.symm ▸ x.property⟩
  choose shifted aa8w iSk using hshift
  have hu (i : Fin (n + 2)) (x : alP 0) :
      (shifted i.castSucc ⟨(x, t i.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G i.castSucc x := by
    rw [iSk]
    convert j4 i.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have hl (i : Fin (n + 2)) (x : alP 0) :
      (shifted i.succ ⟨(x, t i.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G i.castSucc x := by
    rw [iSk]
    have h := jG i.succ x
    rw [aeH] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have hf (x : alP 0) :
      (shifted 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) = G (Fin.last (n + 2)) x := by
    rw [iSk]
    have h := jG 0 x
    rw [fO] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_zero] using h
  have he (x : alP 0) :
      (shifted (Fin.last (n + 2))
        ⟨(x, t (Fin.last (n + 3))), x.property,
          (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G (Fin.last (n + 2)) x := by
    rw [iSk]
    convert j4 (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨sigma, hPL, hvalue, himage, abD⟩ :=
    aa8u (alP 0) t ht B (fun i ↦ J i.castSucc)
      (fun i ↦ G i.castSucc) shifted aa8w kS hu hl _ (G (Fin.last (n + 2)))
      (Homeomorph.refl _) lZ hf he acH
  refine ⟨sigma, ?_, ?_, ?_, ?_⟩
  · simpa only [t, Fin.val_zero, Nat.cast_zero, Fin.val_last, Nat.cast_add,
      Nat.cast_ofNat] using hPL
  · simpa only [t, Fin.val_zero, Nat.cast_zero, Fin.val_last, Nat.cast_add,
      Nat.cast_ofNat] using himage
  · intro i x
    have hx : (x : P2 × ℝ) ∈ alP 0 ×ˢ Icc (t i.castSucc) (t i.succ) := by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        using x.property
    exact (hvalue i ⟨x, hx⟩).trans (iSk i ⟨x, hx⟩)
  · simpa [t] using abD
theorem q3w
    {E : Type*} [Qb E] {n : ℕ}
    (B : Fin (n + 3) → Set E)
    (map : ∀ i, ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ B i)
    (sigma : P2 × ℝ → E)
    (hvalue : ∀ i (x : ↥(alP 0 ×ˢ Icc (i.val : ℝ) (i.val + 1))),
      sigma x = map i ⟨((x : P2 × ℝ).1, (x : P2 × ℝ).2 - i.val), x.property.1,
        by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩)
    (Z : Set E)
    (mJ : ∀ i (x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1)),
      (map i x : E) ∈ Z ↔ (x : P2 × ℝ).1 = (0, 0)) :
    ∀ x ∈ alP 0 ×ˢ Icc (0 : ℝ) (n + 3),
      sigma x ∈ Z ↔ x.1 = (0, 0) := by
  let t : Fin (n + 4) → ℝ := fun i ↦ i.val
  have ht : Qh t := fun _ _ h ↦ Nat.cast_lt.mpr h
  intro x hx
  have hxt : x.2 ∈ Icc (t 0) (t (Fin.last (n + 3))) := by
    simpa only [t, Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
      using hx.2
  obtain ⟨i, hi⟩ := ht.monotone.bpv hxt
  have hi' : x.2 ∈ Icc (i.val : ℝ) (i.val + 1) := by
    simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi
  rw [hvalue i ⟨x, hx.1, hi'⟩]
  exact mJ i _
end PoincareMT.aY.dO
end
section
open Set Geometry AbstractSimplicialComplex PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.dO
theorem mS1 {V W : Type*} [Qi V] [Qi W]
    (f : V ↪ W) (number : W → ℕ) (s t : Finset V) :
    aqM number (s.map f) (t.map f) =
      aqM (number ∘ f) s t := by
  unfold aqM
  rw [← Finset.map_sdiff, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.filter_map, Finset.card_map]
  rfl
theorem gUq
    {E : Type*} [Qc E] [Qd ℝ E] [Qi E]
    (A : SimplicialComplex ℝ E) (number : A.vertices ↪ ℕ)
    (sigma : Triangle A.lJ.toPreAbstractSimplicialComplex → ZMod 2)
    (hcancel : ∀ (t u : Triangle A.lJ.toPreAbstractSimplicialComplex),
      t ≠ u → ∀ s : Edge A.lJ.toPreAbstractSimplicialComplex,
        s.val ⊆ t.val → s.val ⊆ u.val →
        (sigma t + aqM number t.val s.val) +
          (sigma u + aqM number u.val s.val) = 1) :
    ∃ (label : E → ℕ) (sign : Finset E → ZMod 2), InjOn label A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM label t s) +
            (sign u + aqM label u s) = 1 := by
  classical
  let v : A.vertices ↪ E := Function.Embedding.subtype _
  let label : E → ℕ := Function.extend v number (fun _ ↦ 0)
  have agN (x : A.vertices) : label x = number x := v.injective.extend_apply _ _ x
  let face : Triangle A.lJ.toPreAbstractSimplicialComplex → Finset E :=
    fun t ↦ t.val.map v
  have n8 : Function.Injective face := by
    intro t u h
    exact Subtype.ext (Finset.map_injective v h)
  let sign : Finset E → ZMod 2 := Function.extend face sigma (fun _ ↦ 0)
  have hsign (t : Triangle A.lJ.toPreAbstractSimplicialComplex) :
      sign (face t) = sigma t := n8.extend_apply _ _ t
  have hmap (s : Finset E) (hs : s ∈ A.faces) :
      (s.subtype (· ∈ A.vertices)).map v = s :=
    Finset.subtype_map_of_mem (fun x hx ↦ A.down_closed hs
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x))
  have hcard (s : Finset E) (hs : s ∈ A.faces) :
      (s.subtype (· ∈ A.vertices)).card = s.card := by
    exact (Finset.card_map v).symm.trans (congrArg Finset.card (hmap s hs))
  refine ⟨label, sign, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := number.injective (show number ⟨x, hx⟩ = number ⟨y, hy⟩ by
      rw [← agN, ← agN]; exact hxy)
    exact congrArg Subtype.val h
  · intro t ht htc u hu huc htu s hsc hst hsu
    have hs : s ∈ A.faces := A.down_closed ht hst (Finset.card_pos.mp (by omega))
    let t' : Triangle A.lJ.toPreAbstractSimplicialComplex :=
      ⟨t.subtype (· ∈ A.vertices), by change _ ∈ A.faces; rw [hmap t ht]; exact ht,
        (hcard t ht).trans htc⟩
    let u' : Triangle A.lJ.toPreAbstractSimplicialComplex :=
      ⟨u.subtype (· ∈ A.vertices), by change _ ∈ A.faces; rw [hmap u hu]; exact hu,
        (hcard u hu).trans huc⟩
    let s' : Edge A.lJ.toPreAbstractSimplicialComplex :=
      ⟨s.subtype (· ∈ A.vertices), by change _ ∈ A.faces; rw [hmap s hs]; exact hs,
        (hcard s hs).trans hsc⟩
    have hne : t' ≠ u' := by
      intro h
      have hh := congrArg face h
      exact htu (by simpa only [face, t', u', hmap t ht, hmap u hu] using hh)
    have aa8I : s'.val ⊆ t'.val := by
      intro x hx
      exact Finset.mem_subtype.mpr (hst (Finset.mem_subtype.mp hx))
    have aa8J : s'.val ⊆ u'.val := by
      intro x hx
      exact Finset.mem_subtype.mpr (hsu (Finset.mem_subtype.mp hx))
    have h := hcancel t' u' hne s' aa8I aa8J
    have aBt : label ∘ v = number := funext agN
    have hp (r : Finset A.vertices) :
        aqM label (r.map v) (s'.val.map v) =
          aqM number r s'.val := by
      rw [mS1, aBt]
    rw [← hsign t', ← hsign u', ← hp t'.val, ← hp u'.val] at h
    simpa only [face, t', u', s', hmap t ht, hmap u hu, hmap s hs] using h
theorem aa8c
    (K A : SimplicialComplex ℝ (Fin 3 → ℝ)) (hAK : A ≤ K) (hA : A.faces.Finite)
    (R : Set (Fin 3 → ℝ)) (cW : A.space ⊆ frontier R)
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qa (Fin 3 → ℝ) (Fin 3 → ℝ),
      C ∈ jz (Fin 3 → ℝ) ∧ (K.jZ p).space ⊆ C.source ∧
      (K.jZ p).n9 C ∧
      (C.source ⊆ R ∨ ∃ (ell : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (n : Fin 3 → ℝ),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ R ↔ 0 ≤ ell (C y))) :
    ∃ (number : (Fin 3 → ℝ) → ℕ) (sign : Finset (Fin 3 → ℝ) → ZMod 2),
      InjOn number A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset (Fin 3 → ℝ), s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM number t s) +
            (sign u + aqM number u s) = 1 := by
  obtain ⟨number, sign, hsign⟩ :=
    aa8K K A hAK hA R cW ac6
  exact gUq A number sign hsign
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Topology Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
theorem kkb (step : Step s t)
    (B : Qa t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (H : Qa t.Carrier V3) (k : t.Index)
    (hHk : H.source ⊆ (t.charts k).source)
    (hH : (t.charts k).symm.trans H ∈ jz V3)
    (l : s.Index) :
    (s.charts l).symm.trans (B.symm.trans H) ∈ jz V3 := by
  let A := (s.charts l).symm.trans (B.symm.trans (t.charts k))
  let T := (s.charts l).symm.trans (B.symm.trans H)
  let F := (t.charts k).symm.trans H
  have hA : A ∈ jz V3 := by
    simpa only [A, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc] using
      (jz V3).symm (step.e2l B hB k l)
  have hlocal := ((amL F).mp hH).comp
    ((amL A).mp hA)
  have hsub : T.source ⊆ A.source ∩ A ⁻¹' F.source := by
    intro z hz
    have hu : B.symm ((s.charts l).symm z) ∈ (t.charts k).source := hHk hz.2.2
    refine ⟨⟨hz.1, hz.2.1, hu⟩, ?_⟩
    change (t.charts k) (B.symm ((s.charts l).symm z)) ∈ F.source
    refine ⟨(t.charts k).map_source hu, ?_⟩
    change (t.charts k).symm ((t.charts k) (B.symm ((s.charts l).symm z))) ∈ H.source
    rw [(t.charts k).left_inv hu]
    exact hz.2.2
  apply (amL T).mpr
  apply (hlocal.mono T.open_source hsub).congr
  intro z hz
  change H ((t.charts k).symm ((t.charts k) (B.symm ((s.charts l).symm z)))) =
    H (B.symm ((s.charts l).symm z))
  exact congrArg H ((t.charts k).left_inv (hHk hz.2.2))
theorem Step.rah
    (step : Step s t) {R : Set M} (he : PoincareMT.aY.j3 e R)
    {j : V2 → t.Carrier} (hj : e5 t.charts j D)
    (hemb : IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (t.projection ⁻¹' R))
    (kZ : ∀ z : D, j z ∈ frontier (t.projection ⁻¹' R) ↔
      (z : V2) ∈ sphere (0 : V2) 1)
    (a b : D) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (j a)) =
      step.projection (step.inclusion (j b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (j a)) ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3),
      j a ∈ w.left.source ∧ j b ∈ w.right.source ∧
      step.projection (step.inclusion (j a)) ∈ Q.source ∧
      Q.source ⊆ W ∩ w.target ∧ Q (step.projection (step.inclusion (j a))) = 0 ∧
      (∀ l, (s.charts l).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      ((Q.source ⊆ interior (s.projection ⁻¹' R) ∧
          ∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (j '' D ∩ w.left.source) ↔
              (c (Q y)).2 = 0) ∨
        ((∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
          (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔
            (c (Q y)).1.1 = 0) ∧
          ∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (j '' D ∩ w.left.source) ↔
              0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)) ∧
      (∀ z : D, step.projection (step.inclusion (j z)) ∈ frontier (s.projection ⁻¹' R) ↔
        (z : V2) ∈ sphere (0 : V2) 1) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (q : V3 → V2), P.faces.Finite ∧
          P.space = (w.right.trans Q) '' (j '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF q P.space ∧ InjOn q P.space ∧ MapsTo q P.space D ∧
          (∀ z ∈ P.space, j (q z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (j (q z)) = z) ∧
          (∀ z ∈ D, j z ∈ (w.right.trans Q).source → (w.right.trans Q) (j z) ∈ J.space →
            q ((w.right.trans Q) (j z)) = z) ∧
          ∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior D →
            q z ∈ interior (q '' P.space) := by
  classical
  let p := step.projection ∘ step.inclusion
  have hp : Qe p := step.projection.continuous.comp step.inclusion.continuous
  have cF6 : j a ≠ j b := fun h => hab (hemb.injective h)
  obtain ⟨w, ha, hb⟩ := step.dt3.eCO
    (fun y => (step.cc7 y).1)
    (fun y => (step.cc7 y).2) hpair cF6
  obtain ⟨H₀, mYo, _, mYp, mYq, oq⟩ :=
    PoincareMT.aY.mYr
      (t.f9U he) hj hemb hDR kZ a
  obtain ⟨k, hak⟩ := t.cover (j a)
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let T := H₀.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  have aw1 (i : t.Index) : (t.charts i).symm.trans T ∈ jz V3 := by
    have h := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (mYq i).1
    apply (amL _).mpr
    exact h.mono ((t.charts i).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  let V := w.left.source ∩ ((t.charts k).source ∩ p ⁻¹' W)
  have hV : IsOpen V := w.left.open_source.inter
    ((t.charts k).open_source.inter (hW.preimage hp))
  let H := T.restrOpen V hV
  have haH : j a ∈ H.source := ⟨⟨mYo, mem_univ _⟩, ha, hak, haW⟩
  have hHk : H.source ⊆ (t.charts k).source := fun _ hx => hx.2.2.1
  have gaD : H.source ⊆ H₀.source := fun _ hx => hx.1.1
  have hHW : MapsTo p H.source W := fun _ hx => hx.2.2.2
  have apQ : (t.charts k).symm.trans H ∈ jz V3 := by
    apply (amL _).mpr
    exact ((amL _).mp (aw1 k)).mono
      ((t.charts k).symm.trans H).open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
  let Q := w.left.symm.trans H
  have hleft (x : t.Carrier) (hx : x ∈ w.left.source) : w.left.symm (p x) = x :=
    (congrArg w.left.symm (congrFun w.aU2 x)).symm.trans (w.left.left_inv hx)
  have r8 (y : s.Carrier) (hy : y ∈ w.left.target) : p (w.left.symm y) = y :=
    (congrFun w.aU2 (w.left.symm y)).symm.trans (w.left.right_inv hy)
  have haQ : p (j a) ∈ Q.source := by
    refine ⟨?_, ?_⟩
    · change p (j a) ∈ w.left.target
      have heq : w.left (j a) = p (j a) := congrFun w.aU2 (j a)
      exact (congrArg (fun y => y ∈ w.left.target) heq).mp (w.left.map_source ha)
    · change w.left.symm (p (j a)) ∈ H.source
      rw [hleft (j a) ha]
      exact haH
  have hQW : Q.source ⊆ W ∩ w.target := by
    intro y hy
    refine ⟨?_, w.dIL.subset hy.1⟩
    have h := hHW hy.2
    change p (w.left.symm y) ∈ W at h
    rwa [r8 y hy.1] at h
  have hQzero : Q (p (j a)) = 0 := by
    change c.symm (H₀ (w.left.symm (p (j a)))) = 0
    rw [hleft (j a) ha, mYp, map_zero]
  have akn (l : s.Index) : (s.charts l).symm.trans Q ∈ jz V3 :=
    kkb step w.left (fun x _ => congrFun w.aU2 x) H k hHk apQ l
  have bfn (k : t.Index) :
      (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
      (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3 :=
    ⟨step.dhl w.left (fun x _ => congrFun w.aU2 x) Q akn k,
      step.dhl w.right (fun x _ => congrFun w.arF x) Q akn k⟩
  have oL : p ⁻¹' Q.source =
      (w.left.source ∩ p ⁻¹' Q.source) ∪ (w.right.source ∩ p ⁻¹' Q.source) := by
    ext x
    constructor
    · intro hx
      have hxw : x ∈ p ⁻¹' w.target := (hQW hx).2
      rw [w.aS1] at hxw
      exact hxw.elim (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inr ⟨h, hx⟩)
    · exact fun hx => hx.elim And.right And.right
  have jU (y : s.Carrier) : c (Q y) = H₀ (w.left.symm y) := c.apply_symm_apply _
  have aer (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (j '' D ∩ w.left.source) ↔ w.left.symm y ∈ j '' D := by
    constructor
    · rintro ⟨x, ⟨hxD, hx⟩, hxy⟩
      rw [← hxy, hleft x hx]
      exact hxD
    · intro hyD
      exact ⟨w.left.symm y, ⟨hyD, w.left.map_target hy.1⟩, r8 y hy.1⟩
  refine ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, akn, bfn, oL, ?_, ?_, ?_⟩
  · rcases oq with ⟨hinterior, adH⟩ | ⟨wD, iVk⟩
    · refine Or.inl ⟨?_, ?_⟩
      · intro y hy
        have hi := hinterior (gaD hy.2)
        rw [step.c5z R] at hi
        have h := step.dt3.isOpenMap.interior_preimage_subset_preimage_interior
          hi
        change p (w.left.symm y) ∈ interior (s.projection ⁻¹' R) at h
        rwa [r8 y hy.1] at h
      · intro y hy
        rw [aer y hy, jU]
        exact adH (w.left.symm y) (gaD hy.2)
    · have hr (y : s.Carrier) (hy : y ∈ Q.source) :
          y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1 := by
        have h := wD (w.left.symm y) (gaD hy.2)
        rw [step.c5z R] at h
        change p (w.left.symm y) ∈ s.projection ⁻¹' R ↔
          0 ≤ (H₀ (w.left.symm y)).1.1 at h
        rwa [r8 y hy.1, ← jU] at h
      let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
      have hell : ell.toLinearMap ≠ 0 := by
        intro h
        have hv : ell (c.symm ((1, 0), 0)) = 1 := by
          change (c (c.symm ((1, 0), 0))).1.1 = 1
          rw [c.apply_symm_apply]
        change ell.toLinearMap (c.symm ((1, 0), 0)) = 1 at hv
        rw [h, LinearMap.zero_apply] at hv
        exact zero_ne_one hv
      have cW := Q.aN7
        ell.toContinuousAffineMap hell hr
      refine Or.inr ⟨hr, ?_, ?_⟩
      · exact fun y hy => (cW.apply_mem_iff hy).symm
      · intro y hy
        rw [aer y hy, jU]
        exact iVk (w.left.symm y) (gaD hy.2)
  · intro z
    have h : j z ∈ frontier (t.projection ⁻¹' R) ↔
        p (j z) ∈ frontier (s.projection ⁻¹' R) := by
      rw [step.frontier_preimage R]
      rfl
    exact h.symm.trans (kZ z)
  · intro J hJ hJQ
    obtain ⟨_, _, _, _, _, _, iVl, _⟩ :=
      arl (ι := Fin 2)
    obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := iVl
    have hjK : e5 t.charts j K.space := hKD.symm ▸ hj
    have hinj : InjOn j K.space := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hemb.injective
        (show j (⟨x, hKD.subset hx⟩ : D) = j (⟨y, hKD.subset hy⟩ : D) from hxy))
    have htarget : (w.right.trans Q).target = Q.target := by
      apply inter_eq_left.mpr
      intro z hz
      exact w.bG6.symm.subset (hQW (Q.map_target hz)).2
    obtain ⟨P, q, hP, hPs, hq, hqD, hright, hleft⟩ :=
      hjK.egd K hK hinj (w.right.trans Q)
        (fun k => (bfn k).2) J hJ (fun z hz => htarget.symm.subset (hJQ hz))
    refine ⟨P, q, hP, ?_, hq, ?_, ?_, hright, ?_, ?_⟩
    · simpa only [hKD] using hPs
    · intro x hx y hy hxy
      exact (hright x hx).2.symm.trans ((congrArg ((w.right.trans Q) ∘ j) hxy).trans
        (hright y hy).2)
    · exact fun z hz => hKD.subset (hqD hz)
    · intro z hz hzQ hzJ
      exact hleft z (hKD.symm.subset hz) hzQ hzJ
    · intro z hz hzJ hzD
      let B := w.right.trans Q
      let O := interior D ∩ j ⁻¹' B.source
      have hO : IsOpen O :=
        (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
          isOpen_interior B.open_source
      have hcomp : Qg (B ∘ j) O := B.continuousOn.comp
        (hj.continuousOn.mono (fun _ hx => interior_subset hx.1)) (fun _ hx => hx.2)
      have hN : IsOpen (O ∩ (B ∘ j) ⁻¹' interior J.space) :=
        hcomp.isOpen_inter_preimage hO isOpen_interior
      have hpoint : q z ∈ O ∩ (B ∘ j) ⁻¹' interior J.space := by
        refine ⟨⟨hzD, (hright z hz).1⟩, ?_⟩
        change B (j (q z)) ∈ interior J.space
        rw [(hright z hz).2]
        exact hzJ
      have hsub : O ∩ (B ∘ j) ⁻¹' interior J.space ⊆ q '' P.space := by
        intro x hx
        have hxK : x ∈ K.space := hKD.symm.subset (interior_subset hx.1.1)
        have hxB : j x ∈ B.source := hx.1.2
        have hxJ : B (j x) ∈ J.space := interior_subset hx.2
        refine ⟨B (j x), ?_, hleft x hxK hxB hxJ⟩
        rw [hPs]
        exact ⟨⟨j x, ⟨mem_image_of_mem j hxK, hxB⟩, rfl⟩, hxJ⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hN.mem_nhds hpoint) hsub)
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abmH
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R)
    (aGs : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (bNg : aGs.f8) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let J := K.m6 s
    let Z := V.space ∩ (M arc).space
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign =>
      {z | z ∈ face i sign ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
    ∃ (p : (M arc).vertices) (c5H : oN ≃ₜ J.space)
      (eta : Fin 2 → Bool) (bND : oN ≃ₜ ↥(V.space ∩ (M fr).space)),
      let cWo := (azU eta).trans bND
      let bKm := fun i sign => aCH (eta i.rev) sign
      c5H.f8 ∧ cWo.f8 ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔
          (c5H x : E) ∈ {z | z ∈ J.space ∧
            (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
            if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}) ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔
          (cWo x : E) ∈ foot ![aCH (eta 0) eps,
            aCH (eta 1) delta]) ∧
      (∀ signs : Fin 2 → Bool,
        let aWO := fun i => aCH (eta i) (signs i)
        let faces := fun i => face i (aWO i.rev)
        let quarters := fun j : Bool => if j then
          {z | z ∈ J.space ∧
            (if signs 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
            if signs 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
          else foot aWO
        let prescribed := (faces 0 ∪ faces 1) ∪ (quarters false ∪ quarters true)
        let boundary := {z | z ∈ D.space ∧
          (∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0) ∧
          (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
        faces 0 ∩ faces 1 = Z ∧ Disjoint (quarters false) (quarters true) ∧
        (∀ (j : Bool) i (x : oN),
          (x : P2) ∈ ahI (signs 0) (signs 1) →
          ((if j then (c5H x : E) else (cWo x : E)) ∈ faces i ↔
            (x : P2) ∈ afy i (signs i.rev))) ∧
        ∃ rim : Set E, c8 P2 prescribed rim ∧
          prescribed ⊆ boundary ∧ (boundary \ prescribed).Nonempty ∧
          c8 V3
            (D.space ∩ {z | ∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0}) boundary) ∧
      ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
        (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
        (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (a06 : Bool),
        let index := fun j : Bool => if a06 then !j else j
        axis.f8 ∧ (∀ t, (axis t : E) = (aGs ⟨t, hsub t.property⟩ : E)) ∧
        (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
          by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
            if index j then s.centroid ℝ id else (v : E)) ∧
        ∀ i sign, ∃ map : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (bKm i sign),
          map.f8 ∧
          (∀ t : Icc (α : ℝ) (β : ℝ),
            (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
              aGs ⟨t, hsub t.property⟩) ∧
          (∀ j (x : afy i sign),
            (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
              by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                if index j then (c5H ⟨x, axu i sign x.property⟩ : E)
                else (cWo ⟨x, axu i sign x.property⟩ : E)) ∧
          (∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
            (x : P2 × ℝ) ∈ cpF α β ↔ (map x : E) ∈ Z) ∧
          ∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
            (x : P2 × ℝ) ∈ dJe i sign α β ↔
              (map x : E) ∈ outer i (bKm i sign) := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let J := K.m6 s
  let m := s.centroid ℝ id
  let Z := V.space ∩ (M arc).space
  let cMI := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign =>
    {z | z ∈ face i sign ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  obtain ⟨C0, theta, p, T, G, eta, raV, bND, hC, hcv, hzero,
    lX, eiH, ace, hmarks, aso, hJV, cUm, a2e, hvm, gaI,
    hZ, q7, kk8, mYJ, gaJ, hG, kk9,
    kla, gaK, mYK, eiI, iVo, mYL, klb,
    raW, raX, raY, raZ, e23⟩ :=
    abmI hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard v hvs wD bc5
  let a := fun i sign => (T i sign).centroid ℝ id
  let ra2 := fun i sign => segment ℝ m (a i sign)
  let bKm := fun (i : Fin 2) (sign : Bool) => aCH (eta i.rev) sign
  let cWo := (azU eta).trans bND
  let center := fun j : Bool => if j then m else (v : E)
  let corner := fun (j : Bool) i sign => if j then a i sign else raV i (bKm i sign)
  let target := fun j : Bool => if j then J.space else V.space ∩ (M fr).space
  let rad := fun (j : Bool) i sign => if j then ra2 i sign else cMI i (bKm i sign)
  let maps : ∀ j, oN ≃ₜ target j := fun j => by
    cases j
    · exact cWo
    · exact G
  have hmaps (j : Bool) : (maps j).f8 := by
    cases j
    · exact raX
    · exact hG
  have abmJ (j : Bool) (i : Fin 2) (sign : Bool) (x : oN) :
      (x : P2) ∈ afy i sign ↔ (maps j x : E) ∈ rad j i sign := by
    cases j
    · exact raZ i sign x
    · exact kla i sign x
  have abmK (j : Bool) : (maps j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j := by
    cases j
    · have heq : azU eta
          ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ =
        ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ :=
          Subtype.ext (e0i eta)
      change (bND (azU eta _) : E) = (v : E)
      rw [heq]
      exact (klb 0 false ⟨(0, 0), left_mem_segment ℝ _ _⟩).1.mpr rfl
    · exact gaK
  have abmL (j : Bool) (i : Fin 2) (sign : Bool) :
      (maps j ⟨aoj i sign,
        axu i sign (right_mem_segment ℝ _ _)⟩ : E) = corner j i sign := by
    cases j
    · have heq : azU eta
          ⟨aoj i sign, axu i sign (right_mem_segment ℝ _ _)⟩ =
        ⟨aoj i (bKm i sign),
          axu i _ (right_mem_segment ℝ _ _)⟩ :=
            Subtype.ext (mYM eta i sign)
      change (bND (azU eta _) : E) = raV i (bKm i sign)
      rw [heq]
      exact (klb i (bKm i sign)
        ⟨aoj i (bKm i sign), right_mem_segment ℝ _ _⟩).2.mpr rfl
    · exact mYK i sign
  have hZ' : c8 ℝ Z {center false, center true} := by
    rw [gaI] at hZ
    exact hZ
  have hOuter (i : Fin 2) (sign : Bool) :
      c8 ℝ (outer i (bKm i sign)) {center false, center true} := by
    have h := (q7 i (bKm i sign)).2
    rw [gaI] at h
    exact h
  have hrad (j : Bool) (i : Fin 2) (sign : Bool) :
      c8 ℝ (rad j i sign) {center j, corner j i sign} := by
    cases j
    · exact (kk8 i (bKm i sign)).2.1
    · exact (gaJ i sign).1
  have e21 (j : Bool) (i : Fin 2) (sign : Bool) :
      rad j i sign ⊆ outer i (bKm i sign) := by
    cases j
    · exact (gaJ i sign).2.2.1
    · exact (gaJ i sign).2.1
  have cMy (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ target j := by
    cases j
    · exact fun _ hz => ⟨hz.1, hz.2.1⟩
    · exact (gaJ i sign).2.2.2.2.2.2
  have aij (j : Bool) (i : Fin 2) (sign : Bool) : center j ≠ corner j i sign := by
    cases j
    · exact (kk8 i (bKm i sign)).1.symm
    · exact (gaJ i sign).2.2.2.2.2.1.symm
  obtain ⟨α, β, hlt, hsub, axis, a06, mJ, eDL, horder, abmM⟩ :=
    raq center corner target rad
      (fun i sign => face i (bKm i sign)) (fun i sign => outer i (bKm i sign))
      aGs bNg hZ' inter_subset_right hvm
      (fun i sign => (q7 i (bKm i sign)).1) hOuter
      (fun i sign => (gaJ i sign).2.2.2.2.1) hrad e21 cMy aij
      (fun i sign => (gaJ i sign).2.2.2.1) maps hmaps abmJ abmK abmL
  refine ⟨p, G, eta, bND, hG, raX, kk9, raY, ?_,
    α, β, hlt, hsub, axis, a06, mJ, eDL, horder, ?_⟩
  · intro signs
    obtain ⟨aj9, _, hsub, hout, hball, _, hFF, hFC, hJC, eh0⟩ := e23 signs
    rw [union_assoc] at aj9 hsub hout
    refine ⟨hFF, eh0.symm, ?_, _, aj9, hsub, hout, hball⟩
    intro j i x hx
    cases j
    · have hvec : ![aCH (eta 0) (signs 0),
          aCH (eta 1) (signs 1)] =
        (fun i : Fin 2 => if eta i then signs i else !(signs i)) := by
          funext i
          fin_cases i <;> rfl
      have eiJ := (raY (signs 0) (signs 1) x).mp hx
      rw [hvec] at eiJ
      have n8 : (cWo x : E) ∈ face i (bKm i (signs i.rev)) ↔
          (cWo x : E) ∈ cMI i (bKm i (signs i.rev)) := by
        exact ⟨fun hh => (hFC i).subset ⟨eiJ, hh⟩,
          fun hh => ((hFC i).superset hh).2⟩
      exact n8.trans (raZ i (signs i.rev) x).symm
    · have abmN := (kk9 (signs 0) (signs 1) x).mp hx
      have n8 : (G x : E) ∈ face i (bKm i (signs i.rev)) ↔
          (G x : E) ∈ ra2 i (signs i.rev) := by
        exact ⟨fun hh => (hJC i).subset ⟨abmN, hh⟩,
          fun hh => ((hJC i).superset hh).2⟩
      exact n8.trans (kla i (signs i.rev) x).symm
  intro i sign
  obtain ⟨map, hmap, gaL, gaM, cV8, dJd⟩ := abmM i sign
  refine ⟨map, hmap, gaL, ?_, cV8, dJd⟩
  intro j x
  cases a06 <;> cases j <;> exact gaM _ x
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abl1
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space) :
    let Z := (K.m6 {(v : E)}).space ∩ (M arc).space
    c8 ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ b : Icc (0 : ℝ) 1 ≃ₜ Z, b.f8 ∧
        (b ⟨0, le_rfl, zero_le_one⟩ : E) = (s false).centroid ℝ id ∧
        (b ⟨1, zero_le_one, le_rfl⟩ : E) = (s true).centroid ℝ id := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let J := fun j => (K.m6 (s j)).space
  let center := fun j => (s j).centroid ℝ id
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, bnG⟩ := kk1
      hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer v B
      hsource n8 mJ blK wD
  change c8 ℝ Z bZ at hZ
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (K.a04 (Finset.singleton_subset_iff.mpr (hvs j)))
  have a2e (j : Bool) : J j ⊆ (V.link v).space := by
    have hstrict : ({(v : E)} : Finset E) ⊂ s j :=
      (Finset.singleton_subset_iff.mpr (hvs j)).ssubset_of_ne (by
        intro he
        have hc := hcard j
        rw [← he] at hc
        simp at hc)
    simpa only [Finset.centroid_singleton, id_eq] using
      zV (K.eg9 hvK hstrict)
  have dhb (j : Bool) : center j ∈ J j := by
    change (s j).centroid ℝ id ∈ J j
    exact (K.m6 (s j)).vertices_subset_space
      (K.blJ (hMK arc (hs j)))
  have mYD (j : Bool) : center j ∈ (M arc).space := by
    have hm := ((M arc).m6 (s j)).vertices_subset_space
      ((M arc).blJ (hs j))
    exact (M arc).azA.aaN.subset
      (zV ((M arc).bbp (s j)) hm)
  have hne : center false ≠ center true := fun he =>
    Set.disjoint_left.mp hdisj (dhb false) (he ▸ dhb true)
  have fq : bZ = {center false, center true} := by
    obtain ⟨x, y, hxy, hp⟩ := hZ.brT
    have hm (j : Bool) : center j ∈ ({x, y} : Set E) := hp.subset
      ⟨⟨hJV j (dhb j), mYD j⟩, Or.inl (a2e j (dhb j))⟩
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = y from h₁]
    · rw [h₀, show center true = x from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  have hZ' : c8 ℝ Z {center false, center true} := by
    rw [fq] at hZ
    exact hZ
  exact ⟨hZ', hZ'.aDH hne⟩
open Classical in
theorem ablt
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (bc5 : (g v : X) ∉ frontier R)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {eiG : Set E} (aGs : Icc (0 : ℝ) 1 ≃ₜ eiG) (bNg : aGs.f8)
    (gaE : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆ eiG) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let Z := V.space ∩ (M arc).space
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign => {z | z ∈ face i sign ∧
      (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
    let aligned := fun j => (azU (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (a06 : Bool),
      let index := fun j : Bool => if a06 then !j else j
      axis.f8 ∧
      (∀ t, (axis t : E) = aGs ⟨t, hsub t.property⟩) ∧
      (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
          (s (index j)).centroid ℝ id) ∧
      ∀ i sign, ∃ map : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        map.f8 ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            aGs ⟨t, hsub t.property⟩) ∧
        (∀ j (x : afy i sign),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              aligned (index j) ⟨x, axu i sign x.property⟩) ∧
        (∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ cpF α β ↔ (map x : E) ∈ Z) ∧
        (∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ dJe i sign α β ↔ (map x : E) ∈ outer i sign) := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let J := fun j => (K.m6 (s j)).space
  let center := fun j => (s j).centroid ℝ id
  let c := fun (i : Fin 2) z => B (g z) i.castSucc
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign => {z | z ∈ face i sign ∧
    (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let aligned := fun j => (azU (eta j)).trans (G j)
  let rad := fun j i sign => cw3 (J j) c (fun _ => true) i sign
  let corner := fun j i sign => (aligned j ⟨aoj i sign,
    axu i sign (right_mem_segment ℝ _ _)⟩ : E)
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, bnG⟩ := kk1
      hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer v B
      hsource n8 mJ blK wD
  change c8 ℝ Z bZ at hZ
  obtain ⟨hD, aso, lU⟩ := kkV hAC hAR K H g hg abw
    M hMK reg fr arc hreg hfr afn v B hsource n8 bc5
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.bHa hvK ht
    exact hsource ((K.jZ v).convexHull_subset_space hu (htu hzt))
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (K.a04 (Finset.singleton_subset_iff.mpr (hvs j)))
  have a2e (j : Bool) : J j ⊆ (V.link v).space := by
    have hstrict : ({(v : E)} : Finset E) ⊂ s j :=
      (Finset.singleton_subset_iff.mpr (hvs j)).ssubset_of_ne (by
        intro he
        have hc := hcard j
        rw [← he] at hc
        simp at hc)
    simpa only [Finset.centroid_singleton, id_eq] using
      zV (K.eg9 hvK hstrict)
  have dhb (j : Bool) : center j ∈ J j := by
    change (s j).centroid ℝ id ∈ J j
    exact hcenter j ▸ (G j _).property
  have mYD (j : Bool) : center j ∈ (M arc).space := by
    have hm := ((M arc).m6 (s j)).vertices_subset_space
      ((M arc).blJ (hs j))
    exact (M arc).azA.aaN.subset
      (zV ((M arc).bbp (s j)) hm)
  have hne : center false ≠ center true := fun he =>
    Set.disjoint_left.mp hdisj (dhb false) (he ▸ dhb true)
  have fq : bZ = {center false, center true} := by
    obtain ⟨x, y, hxy, hp⟩ := hZ.brT
    have hm (j : Bool) : center j ∈ ({x, y} : Set E) := hp.subset
      ⟨⟨hJV j (dhb j), mYD j⟩, Or.inl (a2e j (dhb j))⟩
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = y from h₁]
    · rw [h₀, show center true = x from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  have gVN (j : Bool) : (aligned j).f8 :=
    kkW (hG j) (eta j)
  have kkX (j : Bool) := mYs (J j) c (eta j) (G j) (hQ j)
  have rap (j : Bool) (i : Fin 2) (sign : Bool) (x : oN) :
      (x : P2) ∈ afy i sign ↔ (aligned j x : E) ∈ rad j i sign :=
    gUU (J j) c (aligned j) (kkX j) i sign x
  have gaG (j : Bool) : (aligned j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j := by
    have heq : azU (eta j)
        ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ =
        ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ :=
      Subtype.ext (e0i (eta j))
    change (G j (azU (eta j) _) : E) = center j
    rw [heq]
    exact hcenter j
  have cMy (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ J j :=
    fun _ hz => hz.1
  have hrad (j : Bool) (i : Fin 2) (sign : Bool) :
      c8 ℝ (rad j i sign) {center j, corner j i sign} := by
    have h := mUL (aligned j) (gVN j) i sign
      (cMy j i sign) (rap j i sign)
    simpa only [gaG] using h
  have e21 (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ outer i sign := by
    intro z hz
    have hzV := hJV j hz.1
    have hzS : z ∈ (M (sheet i)).space := (aer i z (hVK hzV)).mpr
      ((blK i (g z) (hVB hzV)).mpr ⟨interior_subset (lU z hzV), hz.2.1⟩)
    exact ⟨⟨hD.superset hzV, hzS, hz.2.2⟩, Or.inl (a2e j hz.1)⟩
  have aij (j : Bool) (i : Fin 2) (sign : Bool) : center j ≠ corner j i sign := by
    intro he
    have hx := (aligned j).injective (Subtype.ext ((gaG j).trans he))
    exact dY1 i sign (congrArg Subtype.val hx).symm
  have o9 (i : Fin 2) (sign : Bool) :
      c8 ℝ (outer i sign) {center false, center true} := by
    have h := (q7 i sign).2
    change c8 ℝ (outer i sign) bZ at h
    rw [fq] at h
    exact h
  have kS (i : Fin 2) (sign : Bool) : Z ∩ outer i sign = {center false, center true} := by
    rw [← fq]
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (q7 i sign).1.1 (Or.inl h.1), h.2⟩⟩
  have hZ' : c8 ℝ Z {center false, center true} := by
    rw [fq] at hZ
    exact hZ
  exact raq center corner J rad face outer aGs bNg
    hZ' gaE hne (fun i sign => (q7 i sign).1) o9 kS hrad
    e21 cMy aij
    (fun i sign => hdisj.mono (cMy false i sign) (cMy true i sign))
    aligned gVN rap gaG (fun _ _ _ => rfl)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem aboS
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Qe F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → Qa X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s) (signs : Fin 2 → Bool) :
    ∃ z ∈ (K.m6 s).space,
      z ∈ ((K.m6 {(v : E)}).link v).space ∧
      ∀ i : Fin 2, if signs i then 0 < B v (g z) i.castSucc
        else B v (g z) i.castSucc < 0 := by
  obtain ⟨p, T, G, hG, hps, aiw, aao, ra3, hcenter, aCa,
    ra4, ra5, iVp, aso, ra6, abz, hne, apj, apo⟩ :=
    klc hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard
  obtain ⟨eta, jh, aeF⟩ := apo v hvs
  have hlocal (eps delta : Bool) (x : oN) :
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p (K.m6 s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta := by
    rw [aiw]
    change ((G x : E) ∈ (K.m6 s).space ∧
      (if eps then 0 ≤ B p (g (G x)) 0 else B p (g (G x)) 0 ≤ 0) ∧
      (if delta then 0 ≤ B p (g (G x)) 1 else B p (g (G x)) 1 ≤ 0)) ↔ _
    exact and_congr Iff.rfl (and_congr
      (aeF 0 eps (G x) (G x).property)
      (aeF 1 delta (G x) (G x).property))
  obtain ⟨z, hz, hstrict⟩ := aboT
    (K.m6 s).space (fun i z => B v (g z) i.castSucc) eta G hlocal signs
  exact ⟨z, hz, abz v hvs hz, hstrict⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem rbd
    {E : Type*} [Qb E] {A D Z : Set E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hZD : Z ⊆ D)
    {α β γ δ : ℝ} (hαβ : α ≤ β) (hγδ : γ ≤ δ)
    (hsub : Icc α β ⊆ Icc (0 : ℝ) 1) (mYP : Icc γ δ ⊆ Icc (0 : ℝ) 1)
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D)
    (mJ : ∀ x : ↥(oN ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z)
    (aas : ∀ t : Icc α β,
      (H ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = b ⟨t, hsub t.property⟩)
    (canonical : Icc γ δ ≃ₜ Z)
    (c2S : ∀ t : Icc γ δ, (canonical t : E) = b ⟨t, mYP t.property⟩) :
    α = γ ∧ β = δ := by
  have yI (t : Icc α β) : (t : ℝ) ∈ Icc γ δ := by
    let x : ↥(oN ×ˢ Icc α β) := ⟨((0, 0), t),
      axu 0 false (left_mem_segment ℝ _ _), t.property⟩
    have hz : (H x : E) ∈ Z := (mJ x).mp rfl
    let u : Icc γ δ := canonical.symm ⟨H x, hz⟩
    have hcu : (canonical u : E) = H x := congrArg Subtype.val (canonical.apply_symm_apply _)
    have he : (b ⟨t, hsub t.property⟩ : E) = b ⟨u, mYP u.property⟩ :=
      (aas t).symm.trans (hcu.symm.trans (c2S u))
    have htu : (t : ℝ) = u := congrArg Subtype.val (b.injective (Subtype.ext he))
    exact htu.symm ▸ u.property
  have aEm (u : Icc γ δ) : (u : ℝ) ∈ Icc α β := by
    let x : ↥(oN ×ˢ Icc α β) := H.symm ⟨canonical u, hZD (canonical u).property⟩
    have hx : (H x : E) = canonical u := congrArg Subtype.val (H.apply_symm_apply _)
    have fO : (x : P2 × ℝ).1 = (0, 0) := (mJ x).mpr (hx.symm ▸ (canonical u).property)
    let t : Icc α β := ⟨(x : P2 × ℝ).2, x.property.2⟩
    have hxeq : x = ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ := Subtype.ext (Prod.ext fO rfl)
    have he : (b ⟨t, hsub t.property⟩ : E) = b ⟨u, mYP u.property⟩ :=
      (aas t).symm.trans ((congrArg (fun p => (H p : E)) hxeq).symm.trans
        (hx.trans (c2S u)))
    have htu : (t : ℝ) = u := congrArg Subtype.val (b.injective (Subtype.ext he))
    exact htu ▸ t.property
  exact ⟨le_antisymm (aEm ⟨γ, le_rfl, hγδ⟩).1 (yI ⟨α, le_rfl, hαβ⟩).1,
    le_antisymm (yI ⟨β, hαβ, le_rfl⟩).2 (aEm ⟨δ, hγδ, le_rfl⟩).2⟩
theorem abm8
    {E : Type*} [Qb E] {A D J : Set E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) {α β : ℝ} (hαβ : α ≤ β)
    (hsub : Icc α β ⊆ Icc (0 : ℝ) 1)
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D)
    (G : oN ≃ₜ J) (j : Bool) (τ : Icc (0 : ℝ) 1)
    (aas : ∀ x : oN,
      (H ⟨(x, if j then β else α), x.property, by cases j <;> simp [hαβ]⟩ : E) = G x)
    (hcenter : (G ⟨(0, 0), axu 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = b τ)
    (mJ : ∀ t : Icc α β,
      (H ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = b ⟨t, hsub t.property⟩) :
    (if j then β else α) = (τ : ℝ) := by
  let t : Icc α β := ⟨if j then β else α, by cases j <;> simp [hαβ]⟩
  have he := (mJ t).symm.trans ((aas ⟨(0, 0),
    axu 0 false (left_mem_segment ℝ _ _)⟩).trans hcenter)
  exact congrArg Subtype.val (b.injective (Subtype.ext he))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem abl2
    {E : Type*} [Qc E] [Qd ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : Qh t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, oN ≃ₜ J e)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (kS : ∀ e : Fin (n + 1), B e.castSucc ∩ B e.succ = J e)
    (acH : ∀ i j, i.val + 1 < j.val → Disjoint (B i) (B j))
    (j4 : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (jG : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x) :
    ∃ H : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ≃ₜ (⋃ i, B i),
      H.f8 ∧ ∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))),
        (H ⟨x, x.property.1,
          (ht.monotone (Fin.zero_le _)).trans x.property.2.1,
          x.property.2.2.trans (ht.monotone (Fin.le_last _))⟩ : E) = map i x := by
  classical
  let S := fun i : Fin (n + 2) => oN ×ˢ Icc (t i.castSucc) (t i.succ)
  have aj4 (i j : Fin (n + 2)) (hij : i < j) :
      (∀ x : S i, (x : P2 × ℝ) ∈ S j ↔ (map i x : E) ∈ B j) ∧
      (∀ x : S j, (x : P2 × ℝ) ∈ S i ↔ (map j x : E) ∈ B i) ∧
      ∀ (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j),
        (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    by_cases hnext : i.val + 1 = j.val
    · obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 1), e.castSucc = i ∧ e.succ = j := by
        exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
      subst i
      subst j
      have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have hu (x : S e.castSucc) : (map e.castSucc x : E) ∈ J e ↔
          (x : P2 × ℝ).2 = t e.castSucc.succ :=
        f9u ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩
          (map e.castSucc) (G e) (j4 e) x
      have hl (x : S e.succ) : (map e.succ x : E) ∈ J e ↔
          (x : P2 × ℝ).2 = t e.succ.castSucc :=
        f9u ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩
          (map e.succ) (G e) (jG e) x
      refine ⟨?_, ?_, ?_⟩
      · intro x
        have hs : (x : P2 × ℝ) ∈ S e.succ ↔
            (x : P2 × ℝ).2 = t e.castSucc.succ := by
          constructor
          · intro hx
            exact le_antisymm x.property.2.2 (htime ▸ hx.2.1)
          · intro hx
            refine ⟨x.property.1, ?_, ?_⟩
            · rw [hx, htime]
            · rw [hx, htime]
              exact (ht Fin.castSucc_lt_succ).le
        have hb : (map e.castSucc x : E) ∈ B e.succ ↔ (map e.castSucc x : E) ∈ J e := by
          rw [← kS]
          exact ⟨fun hx => ⟨(map e.castSucc x).property, hx⟩, fun hx => hx.2⟩
        exact hs.trans ((hu x).symm.trans hb.symm)
      · intro x
        have hs : (x : P2 × ℝ) ∈ S e.castSucc ↔
            (x : P2 × ℝ).2 = t e.succ.castSucc := by
          constructor
          · intro hx
            exact le_antisymm (htime ▸ hx.2.2) x.property.2.1
          · intro hx
            refine ⟨x.property.1, ?_, ?_⟩
            · rw [hx, ← htime]
              exact (ht Fin.castSucc_lt_succ).le
            · rw [hx, htime]
        have hb : (map e.succ x : E) ∈ B e.castSucc ↔ (map e.succ x : E) ∈ J e := by
          rw [← kS]
          exact ⟨fun hx => ⟨hx, (map e.succ x).property⟩, fun hx => hx.1⟩
        exact hs.trans ((hl x).symm.trans hb.symm)
      · intro x hi hj
        have hx : x.2 = t e.castSucc.succ := le_antisymm hi.2.2 (htime ▸ hj.2.1)
        let y : oN := ⟨x.1, hi.1⟩
        have hleft : (⟨x, hi⟩ : S e.castSucc) =
            ⟨(y, t e.castSucc.succ), y.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ :=
          Subtype.ext (Prod.ext rfl hx)
        have hright : (⟨x, hj⟩ : S e.succ) =
            ⟨(y, t e.succ.castSucc), y.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ :=
          Subtype.ext (Prod.ext rfl (hx.trans (congrArg t htime)))
        rw [hleft, hright, j4, jG]
    · have o8 : i.val + 1 < j.val := by omega
      have htime : t i.succ < t j.castSucc := ht (by change i.val + 1 < j.val; exact o8)
      have aso (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) : False :=
        (not_lt_of_ge (hi.2.2.trans' hj.2.1)) htime
      have gTp := Set.disjoint_left.mp (acH i j o8)
      exact ⟨fun x => iff_of_false (aso x x.property) (gTp (map i x).property),
        fun x => iff_of_false (fun hx => aso x hx x.property)
          (fun hx => gTp hx (map j x).property),
        fun x hi hj => (aso x hi hj).elim⟩
  have adq (i j) (x : S i) : (x : P2 × ℝ) ∈ S j ↔ (map i x : E) ∈ B j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (aj4 i j hij).1 x
    · exact iff_of_true x.property (map i x).property
    · exact (aj4 j i hji).2.1 x
  have hagree (i j) (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) :
      (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (aj4 i j hij).2.2 x hi hj
    · rfl
    · exact ((aj4 j i hji).2.2 x hj hi).symm
  obtain ⟨H, hH, aas⟩ := Homeomorph.cwF S B map hmap adq hagree
  have axH : (⋃ i, S i) = oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1, (ht.monotone (Fin.zero_le _)).trans hi.2.1,
        hi.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hx
      obtain ⟨i, hi⟩ := ht.monotone.bpv hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨(Homeomorph.setCongr axH.symm).trans H, hH.setCongr axH rfl, ?_⟩
  exact aas
theorem abl3
    {E : Type*} [Qc E] [Qd ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : Qh t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, oN ≃ₜ J e)
    (hG : ∀ e, (G e).f8)
    (left right : Fin (n + 1) → Fin 2 → Bool)
    (initial : Fin 2 → Bool)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (kS : ∀ e : Fin (n + 1), B e.castSucc ∩ B e.succ = J e)
    (acH : ∀ i j, i.val + 1 < j.val → Disjoint (B i) (B j))
    (j4 : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e (azU (left e) x))
    (jG : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e (azU (right e) x)) :
    ∃ (frame : Fin (n + 2) → Fin 2 → Bool)
      (H : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ≃ₜ (⋃ i, B i)),
      frame 0 = initial ∧ H.f8 ∧
      ∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))),
        (H ⟨x, x.property.1,
          (ht.monotone (Fin.zero_le _)).trans x.property.2.1,
          x.property.2.2.trans (ht.monotone (Fin.le_last _))⟩ : E) =
          map i (dJz
            (azU (frame i)) (t i.castSucc) (t i.succ) x) := by
  classical
  obtain ⟨frame, gBl, hframe⟩ := q9m n left right initial
  let maps := fun i => (dJz
    (azU (frame i)) (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).f8 :=
    (gUT
      (mX4 (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e => ((azU (frame e.castSucc)).trans
    (azU (left e))).trans (G e)
  have hu (e) (x : oN) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x := by
    exact j4 e (azU (frame e.castSucc) x)
  have hl (e) (x : oN) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (jG e (azU (frame e.succ) x)).trans
      (congrArg Subtype.val (q9O
        (G e) (left e) (right e) (frame e.castSucc) (frame e.succ) (hframe e) x)).symm
  obtain ⟨H, hH, aas⟩ := abl2 t ht B J joint maps hmaps
    kS acH hu hl
  exact ⟨frame, H, gBl, hH, aas⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem kjy
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (signs : Fin 2 → Bool) (α β : ℝ) (hαβ : α < β)
    (F : Fin 2 → Set E) (Q : Bool → Set E) (Z N S rim : Set E)
    (dqb : c8 V3 N S)
    (aSZ : c8 P2 ((F 0 ∪ F 1) ∪ (Q false ∪ Q true)) rim)
    (hSub : (F 0 ∪ F 1) ∪ (Q false ∪ Q true) ⊆ S)
    (hOut : (S \ ((F 0 ∪ F 1) ∪ (Q false ∪ Q true))).Nonempty)
    (f : ∀ i, ↥(afy i (signs i.rev) ×ˢ Icc α β) ≃ₜ F i)
    (e : ∀ j, ahI (signs 0) (signs 1) ≃ₜ Q j)
    (hf : ∀ i, (f i).f8) (he : ∀ j, (e j).f8)
    (hinter : F 0 ∩ F 1 = Z) (hdisj : Disjoint (Q false) (Q true))
    (z : Icc α β → E)
    (mJ : ∀ x : ↥(afy 0 (signs 1) ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f 0 x : E) ∈ Z)
    (hz : ∀ i (t : Icc α β),
      (f i ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (kS : ∀ j i (x : ahI (signs 0) (signs 1)),
      (e j x : E) ∈ F i ↔ (x : P2) ∈ afy i (signs i.rev))
    (aas : ∀ i j (x : afy i (signs i.rev)),
      (f i ⟨(x, if j then β else α), x.property,
        by cases j <;> simp [hαβ.le]⟩ : E) =
          e j ⟨x, c5u signs i x.property⟩) :
    ∃ H : ↥(ahI (signs 0) (signs 1) ×ˢ Icc α β) ≃ₜ N,
      H.f8 ∧
      (∀ i (x : ↥(afy i (signs i.rev) ×ˢ Icc α β)),
        (H ⟨x, c5u signs i x.property.1, x.property.2⟩ : E) = f i x) ∧
      (∀ j (x : ahI (signs 0) (signs 1)),
        (H ⟨(x, if j then β else α), x.property, by cases j <;> simp [hαβ.le]⟩ : E) = e j x) ∧
      ∀ x : ↥(ahI (signs 0) (signs 1) ×ˢ Icc α β),
        (x : P2 × ℝ) ∈
          (bU5 (signs 0) (signs 1) ×ˢ Icc α β) ∪
            cMx (signs 0) (signs 1) α β ↔ (H x : E) ∈ S := by
  classical
  let D := (F 0 ∪ F 1) ∪ (Q false ∪ Q true)
  let complement := S \ (D \ rim)
  obtain ⟨p, hp, hpf, hpe⟩ := ablS
    signs α β hαβ F Q Z f e hf he hinter hdisj z mJ hz kS aas
  obtain ⟨axH, hOuter, aboK, aboL⟩ :=
    abny (signs 0) (signs 1) α β hαβ
  have aboM : c8 P2 complement rim :=
    dqb.cc1 (by simp) aSZ hSub hOut
  have rb1 : complement ∪ D = S := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hSub hx
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inr hd
      · exact Or.inl ⟨hx, fun h => hd h.1⟩
  have aboN : complement ∩ D = rim := by
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      by_contra hr
      exact hxC.2 ⟨hxD, hr⟩
    · intro hx
      exact ⟨⟨hSub (aSZ.1 hx), fun h => h.2 hx⟩, aSZ.1 hx⟩
  have lW (x : cMx (signs 0) (signs 1) α β) :
      (x : P2 × ℝ) ∈ e3A (signs 0) (signs 1) α β ↔ (p x : E) ∈ rim :=
    aboO aboK aSZ p hp x
  obtain ⟨b, hb, aboP, _, _⟩ := hOuter.dgR
    aboM aboL aboN p hp lW
  have bGD : c8 V3 N (complement ∪ D) := rb1.symm ▸ dqb
  obtain ⟨H, hH, hHb, eVv⟩ := axH.exists_extension bGD b hb
  have bNs (x : cMx (signs 0) (signs 1) α β) :
      (H ⟨x, axH.1 (Or.inr x.property)⟩ : E) = p x :=
    (congrArg Subtype.val (hHb ⟨x, Or.inr x.property⟩)).trans
      (congrArg Subtype.val (aboP x))
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro i x
    exact (bNs ⟨x, Or.inl ⟨mYB signs i x.property.1,
      x.property.2⟩⟩).trans (hpf i x)
  · intro j x
    exact (bNs ⟨(x, if j then β else α), Or.inr ⟨x.property,
      by cases j <;> simp⟩⟩).trans (hpe j x)
  · intro x
    simpa only [rb1] using eVv x
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem mUQ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F rF : Set E}
    (Q O U : Bool → Set E) (a b : Bool → E)
    (hF : c8 P2 F rF)
    (hQ : ∀ j, c8 P2 (Q j) (O j ∪ U j))
    (hU : ∀ j, c8 ℝ (U j) {a j, b j})
    (hne : ∀ j, a j ≠ b j) (dX6 : ∀ j, U j ⊆ rF)
    (kS : ∀ j, F ∩ Q j = U j) (hdisj : Disjoint (Q false) (Q true)) :
    let r₀ := (rF ∪ (O false ∪ U false)) \ (U false \ {a false, b false})
    let rim := (r₀ ∪ (O true ∪ U true)) \ (U true \ {a true, b true})
    c8 P2 ((F ∪ Q false) ∪ Q true) rim := by
  let r₀ := (rF ∪ (O false ∪ U false)) \ (U false \ {a false, b false})
  have fO : c8 P2 (F ∪ Q false) r₀ :=
    hF.fum (hQ false) (hU false) (dX6 false)
      (fun _ hz => Or.inr hz) (hne false) (kS false)
  have hUQ (j : Bool) : U j ⊆ Q j := (kS j).symm.subset.trans inter_subset_right
  have abnm : U true ⊆ r₀ := by
    intro z hz
    refine ⟨Or.inl (dX6 true hz), ?_⟩
    rintro ⟨hu, _⟩
    exact Set.disjoint_left.mp hdisj (hUQ false hu) (hUQ true hz)
  have kJ : (F ∪ Q false) ∩ Q true = U true := by
    rw [union_inter_distrib_right, kS true, hdisj.inter_eq, union_empty]
  exact fO.fum (hQ true) (hU true) abnm
    (fun _ hz => Or.inr hz) (hne true) kJ
end PoincareMT.aY.dO
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem cEH.q16
    {X I : Type*} [Qb X]
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : cEH f Z base H c τ (1 / 4))
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (U : I → Set V2) (a b : I)
    (hcover : ⋃ i, U i = aac f D2)
    (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    (∀ i, U i ⊆ D.A ∪ D.C ∨ Disjoint (U i) (D.A ∪ D.C)) ∧
      (∀ i, U i ⊆ (D.A ∪ D.M) ∪ D.C ∨ Disjoint (U i) ((D.A ∪ D.M) ∪ D.C)) ∧
      (U a ∩ Q2).Nonempty ∧
      ¬ U a ⊆ D.A ∪ D.C ∧ ¬ U a ⊆ (D.A ∪ D.M) ∪ D.C := by
  have akf := mZp c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.gT4) D.gT5.inter_eq
    (by simpa only [inter_comm] using D.gT6)
    (by simpa only [inter_comm] using D.gT7) D.gT8.inter_eq
    (by simpa only [inter_comm] using D.gT9)
  have aa9 : aac f D2 ∩
      ((c false '' source) ∪ (c true '' source)) ⊆ U a ∪ U b := by
    rw [ha, hb]
    exact (mZo c hcS hdisj hτ kL h0 h1).subset
  have ha' : Disjoint (U a) ((D.A ∪ D.M) ∪ D.C) := ha ▸ akf.1
  have hb' : Disjoint (U b) ((D.A ∪ D.M) ∪ D.C) := hb ▸ akf.2
  obtain ⟨iRD, iRE⟩ := abpT U a b
    D.ehF.isCompact.isClosed D.eC0.isCompact.isClosed D.ehG.isCompact.isClosed
    D.e2w D.e2v D.dYS D.cover hcover (fun _ h ↦ h.1)
    hconn hpairwise aa9 ha' hb'
  have hx : c false (0, 0) ∈ U a := by
    rw [ha]
    exact ⟨(0, 0), ⟨by norm_num, rfl⟩, rfl⟩
  have hxQ : c false (0, 0) ∈ Q2 :=
    (hcQ false (0, 0) (by norm_num [source])).mpr (Or.inl rfl)
  have fu6 : ¬ U a ⊆ (D.A ∪ D.M) ∪ D.C :=
    fun h ↦ disjoint_left.mp ha' hx (h hx)
  have cQ : D.A ∪ D.C ⊆ (D.A ∪ D.M) ∪ D.C := by
    rintro x (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  exact ⟨iRD, iRE, ⟨_, hx, hxQ⟩, fun h ↦ fu6 (h.trans cQ), fu6⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aa8M :
    ∃ h : V2 → ℝ, fF h D ∧
      ∀ x ∈ D, h x ∈ Icc (0 : ℝ) (1 / 2) ∧ (h x = 0 ↔ x ∈ Q) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  obtain ⟨J, hJ, hJQ⟩ := a2d (ι := Fin 2)
  obtain ⟨h, hPL, hh⟩ := K.iPE J hK hJ
    (hJQ.subset.trans (sphere_subset_closedBall.trans hKD.symm.subset))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨h, hKD ▸ hPL, ?_⟩
  intro x hx
  have hbound := hh x (hKD.symm.subset hx)
  simpa only [hJQ] using hbound
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem aa6N
    {X : Type*} [Qb X] {Z : Set X} {base : Z}
    {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    {f : V2 → X} {c : Bool → P2 → V2} {τ : C3 → X}
    (D : cEH f Z base G c τ (1 / 4))
    (hf : Qg f D2) (hfZ : MapsTo f Q2 Z)
    {J K : Set V2}
    (qA : I01 ≃ₜ (D.A ∩ Q2 : Set V2)) (qC : I01 ≃ₜ (D.C ∩ Q2 : Set V2))
    (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
    (c5g : (qA 0 : V2) = c false (0, adl (!D.s0)))
    (c5h : (qA 1 : V2) = c false (1, adl (!D.s0)))
    (dg1 : (qC 0 : V2) = c true (0, adl (!D.s1)))
    (cQk : (qC 1 : V2) = c true (1, adl (!D.s1)))
    (dg2 : (qD 0 : V2) = c true (0, adl D.s1))
    (dg3 : (qB 1 : V2) = c true (1, adl D.s1))
    (hJK : J ∪ K = D.M ∩ Q2)
    (e2K : Path D.E0.a D.E1.a) (cNew : Path D.E1.c D.E0.c)
    (iyK : ∀ t, (e2K t : X) = f (qA t))
    (aa9I : ∀ t, (cNew.symm t : X) = f (qC t))
    (RU RV : Path D.E0.c D.E0.c)
    (hU : RU.Homotopic (((D.E0.U.symm.trans e2K).trans D.E1.U).trans cNew))
    (hcases :
      (∃ (dNew : Path D.E0.l D.E0.r) (bNew : Path D.E1.r D.E1.l),
        (qD 1 : V2) = c false (0, adl D.s0) ∧
        (qB 0 : V2) = c false (1, adl D.s0) ∧
        (∀ t, (dNew t : X) = f (qD t)) ∧ (∀ t, (bNew t : X) = f (qB t)) ∧
        RV.Homotopic (((((((D.E0.R.symm.trans dNew.symm).trans D.E0.L).trans e2K).trans
          D.E1.L.symm).trans bNew.symm).trans D.E1.R).trans cNew)) ∨
      (∃ (dNew : Path D.E0.l D.E1.r) (bNew : Path D.E0.r D.E1.l),
        (qD 1 : V2) = c false (1, adl D.s0) ∧
        (qB 0 : V2) = c false (0, adl D.s0) ∧
        (∀ t, (dNew t : X) = f (qD t)) ∧ (∀ t, (bNew t : X) = f (qB t)) ∧
        RV.Homotopic (((((((D.E0.R.symm.trans bNew).trans D.E1.L).trans e2K.symm).trans
          D.E0.L.symm).trans dNew).trans D.E1.R).trans cNew)))
    (p : Path base D.E0.z) (q : Path base D.E1.z) :
    (p.trans D.E0.rc).auX RU ∉ G ∨
      (p.trans D.E0.rc).auX RV ∉ G := by
  have hQD : Q2 ⊆ D2 := sphere_subset_closedBall
  have hLQ : D.L ⊆ Q2 := (subset_union_left.trans D.gUw.subset).trans inter_subset_right
  have hRQ : D.R ⊆ Q2 := (subset_union_right.trans D.gUw.subset).trans inter_subset_right
  have hl0 : c false (0, adl D.s0) ∈ D.L := D.gUt.1 (by simp)
  have hr1 : c false (1, adl D.s0) ∈ D.R := D.gUu.1 (by simp)
  have huL : D.u ∈ D.L := D.gUt.1 (by simp)
  have hvR : D.v ∈ D.R := D.gUu.1 (by simp)
  have hC (mTd : Path D.E1.c D.E0.c)
      (l2a : ∀ t, (mTd t : X) = f (D.pC.chart t)) : cNew.Homotopic mTd := by
    have h := e2t qC
      (unitInterval.symmHomeomorph.trans D.pC.chart) dg1 cQk
      (by simpa using D.pC.ehP) (by simpa using D.pC.cvM)
      f (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2)
      cNew.symm mTd.symm aa9I (fun t ↦ l2a (unitInterval.symm t))
    simpa only [Path.symm_symm] using h.symm₂
  rcases D.cases with ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _, _, hout⟩ |
    ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _, _, hout⟩
  · obtain ⟨hJ, hK⟩ := q4r D.gUt D.gUu D.gUv
      (hJK.trans D.gUw.symm) qD qB dg2 dg3 (hu ▸ huL) (hv ▸ hvR)
    subst J K
    have hA : e2K.Homotopic a := e2t qA D.pA.chart
      c5g c5h D.pA.cvM D.pA.ehP f
      (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2) e2K a iyK ha
    have hC' := hC γ hγ
    rcases hcases with ⟨dNew, bNew, dt9, dYU, eVj, iSt, hV⟩ |
      ⟨dNew, bNew, dt9, dYU, eVj, iSt, hV⟩
    · have hD : dNew.Homotopic d := e2t qD
        (unitInterval.symmHomeomorph.trans D.pL.chart) dg2 dt9
        (by simpa using D.pL.ehP.trans hu) (by simpa using D.pL.cvM)
        f (hf.mono (hLQ.trans hQD)) (fun _ hx ↦ hfZ (hLQ hx))
        dNew d eVj hd
      have hB : bNew.Homotopic β := e2t qB
        (unitInterval.symmHomeomorph.trans D.pR.chart) dYU dg3
        (by simpa using D.pR.ehP) (by simpa using D.pR.cvM.trans hv)
        f (hf.mono (hRQ.trans hQD)) (fun _ hx ↦ hfZ (hRQ hx))
        bNew β iSt hβ
      apply aa9A D.E0 D.E1 G p q a β γ d RU RV
      · exact hU.trans ((((Path.Homotopic.refl _).hcomp hA).hcomp (.refl _)).hcomp hC')
      · exact hV.trans ((((((((Path.Homotopic.refl _).hcomp hD.symm₂).hcomp (.refl _)).hcomp
          hA).hcomp (.refl _)).hcomp hB.symm₂).hcomp (.refl _)).hcomp hC')
      · exact hout p q
    · exact (Set.disjoint_left.mp D.gUv (dt9 ▸ (qD 1).property) hr1).elim
  · obtain ⟨hJ, hK⟩ := q4r D.gUu D.gUt D.gUv.symm
      (hJK.trans (D.gUw.symm.trans (union_comm D.L D.R))) qD qB dg2 dg3
      (hv ▸ hvR) (hu ▸ huL)
    subst J K
    have hA : e2K.Homotopic a.symm := e2t qA D.pA.chart
      c5g c5h D.pA.cvM D.pA.ehP f
      (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2) e2K a.symm iyK
      (fun t ↦ by simpa using ha (unitInterval.symm t))
    have hC' := hC γ hγ
    rcases hcases with ⟨dNew, bNew, dt9, dYU, eVj, iSt, hV⟩ |
      ⟨dNew, bNew, dt9, dYU, eVj, iSt, hV⟩
    · exact (Set.disjoint_left.mp D.gUv hl0 (dt9 ▸ (qD 1).property)).elim
    · have hD : dNew.Homotopic d := e2t qD D.pR.chart
        dg2 dt9 (D.pR.cvM.trans hv) D.pR.ehP f
        (hf.mono (hRQ.trans hQD)) (fun _ hx ↦ hfZ (hRQ hx)) dNew d eVj hd
      have hB : bNew.Homotopic β := e2t qB D.pL.chart
        dYU dg3 D.pL.cvM (D.pL.ehP.trans hu) f
        (hf.mono (hLQ.trans hQD)) (fun _ hx ↦ hfZ (hLQ hx)) bNew β iSt hβ
      apply aa9B D.E0 D.E1 G p q a β γ d RU RV
      · exact hU.trans ((((Path.Homotopic.refl _).hcomp hA).hcomp (.refl _)).hcomp hC')
      · have hAi : e2K.symm.Homotopic a := by simpa only [Path.symm_symm] using hA.symm₂
        exact hV.trans ((((((((Path.Homotopic.refl _).hcomp hB).hcomp (.refl _)).hcomp
          hAi).hcomp (.refl _)).hcomp hD).hcomp (.refl _)).hcomp hC')
      · exact hout p q
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dID
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
noncomputable section
def bcR (b : Bool) : ℝ := if b then 1 else -1
def bUZ (b : Bool) : Set E := D ×ˢ {bcR b}
def cpy : Set E := Q ×ˢ Icc (-1 : ℝ) 1
def dYF : E →L[ℝ] (V1 × V2) :=
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ V2 ℝ).prod
    (ContinuousLinearMap.fst ℝ V2 ℝ)
def dtX : E →L[ℝ] (V1 × V2) :=
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ V2 ℝ).prod
    ((3 / 2 : ℝ) • ContinuousLinearMap.fst ℝ V2 ℝ)
theorem f78 {x : E} (hx : x ∈ cpy) :
    dYF x ∈ closedBall (0 : V1) 1 ×ˢ Q := by
  refine ⟨?_, hx.1⟩
  rw [mem_closedBall_zero_iff]
  change ‖(fun _ : Fin 1 ↦ x.2)‖ ≤ 1
  rw [pi_norm_const, Real.norm_eq_abs]
  exact abs_le.mpr hx.2
theorem mOv {x : E} (hx : x ∈ D ×ˢ Icc (-1 : ℝ) 1) :
    dtX x ∈ closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 2 := by
  constructor
  · rw [mem_closedBall_zero_iff]
    change ‖(fun _ : Fin 1 ↦ x.2)‖ ≤ 1
    rw [pi_norm_const, Real.norm_eq_abs]
    exact abs_le.mpr hx.2
  · rw [mem_closedBall_zero_iff]
    change ‖(3 / 2 : ℝ) • x.1‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hn := mem_closedBall_zero_iff.mp hx.1
    linarith
theorem mOw (b : Bool) : bcR b ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [bcR]
theorem mOx (b : Bool) {x : E} (hx : x ∈ bUZ b) :
    (dtX x).1 ∈ sphere (0 : V1) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖(fun _ : Fin 1 ↦ x.2)‖ = 1
  rw [pi_norm_const, show x.2 = bcR b from hx.2]
  cases b <;> norm_num [bcR]
theorem f77 :
    aWM (-1 : ℝ) 1 = (bUZ false ∪ bUZ true) ∪ cpy := by
  ext x
  simp only [aWM, bUZ, cpy, bcR, Bool.false_eq_true,
    if_false, if_true, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  tauto
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  (T : dID L e)
def bbu (x : E) : lY (Fin 1) (Fin 2) L :=
  if x.2 = -1 ∨ x.2 = 1 then awr (Fin 1) (Fin 2) L (dtX x)
  else T.map (dYF x)
theorem dtW (b : Bool) {x : E} (hx : x ∈ bUZ b) :
    T.bbu x = awr (Fin 1) (Fin 2) L (dtX x) := by
  have ht : x.2 = bcR b := hx.2
  cases b <;> simp [bbu, ht, bcR]
theorem dIC {x : E} (hx : x ∈ cpy) :
    T.bbu x = T.map (dYF x) := by
  dsimp only [bbu]
  split_ifs with ht
  · symm
    apply T.brW
    refine ⟨?_, hx.1⟩
    rw [mem_sphere_zero_iff_norm]
    change ‖(fun _ : Fin 1 ↦ x.2)‖ = 1
    rw [pi_norm_const]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  · rfl
theorem aa0r (b : Bool) {x : E} (hx : x ∈ bUZ b) :
    T.bbu x ∈ frontier (p7 (Fin 1) (Fin 2) L) := by
  rw [T.dtW b hx, p7, frontier_prod_univ_eq,
    frontier_closedBall _ one_ne_zero]
  exact ⟨mOx b hx, mem_univ _⟩
theorem mOt {h : Qa (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h) :
    InjOn T.bbu (aWM (-1 : ℝ) 1) := by
  have hlift : Function.Injective dtX := by
    intro x y hxy
    have hfst : (3 / 2 : ℝ) • x.1 = (3 / 2 : ℝ) • y.1 := congrArg Prod.snd hxy
    have fO : x.1 = y.1 := by
      have hf := congrArg (fun z : V2 ↦ (2 / 3 : ℝ) • z) hfst
      simpa only [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
        one_smul] using hf
    exact Prod.ext fO (congrArg (fun z : V1 × V2 ↦ z.1 0) hxy)
  have adJ (b c : Bool) {x y : E} (hx : x ∈ bUZ b) (hy : y ∈ bUZ c)
      (hxy : T.bbu x = T.bbu y) : x = y := by
    rw [T.dtW b hx, T.dtW c hy] at hxy
    apply hlift (retained.cEw ?_ ?_ hxy)
    · exact mOv ⟨hx.1, (show x.2 = bcR b from hx.2) ▸ mOw b⟩
    · exact mOv ⟨hy.1, (show y.2 = bcR c from hy.2) ▸ mOw c⟩
  have kH : InjOn T.bbu cpy := by
    intro x hx y hy hxy
    rw [T.dIC hx, T.dIC hy,
      T.map_eq ⟨dYF x, f78 hx⟩,
      T.map_eq ⟨dYF y, f78 hy⟩] at hxy
    have heq := congrArg Subtype.val (T.parametrization.injective (Subtype.ext hxy))
    exact Prod.ext (congrArg Prod.snd heq) (congrArg (fun z : V1 × V2 ↦ z.1 0) heq)
  have mD (b : Bool) {x y : E} (hx : x ∈ bUZ b) (hy : y ∈ cpy)
      (hxy : T.bbu x = T.bbu y) : x = y := by
    have hold : (T.parametrization ⟨dYF y, f78 hy⟩ :
        lY (Fin 1) (Fin 2) L) ∈
          frontier (p7 (Fin 1) (Fin 2) L) := by
      rw [← T.map_eq, ← T.dIC hy, ← hxy]
      exact T.aa0r b hx
    have hq := (T.e16 ⟨dYF y, f78 hy⟩).mp hold
    have habs : |y.2| = 1 := by
      rw [mem_sphere_zero_iff_norm] at hq
      change ‖(fun _ : Fin 1 ↦ y.2)‖ = 1 at hq
      simpa only [pi_norm_const, Real.norm_eq_abs] using hq
    have ht : y.2 = -1 ∨ y.2 = 1 := by
      rcases le_total 0 y.2 with ht | ht
      · exact Or.inr (by rwa [abs_of_nonneg ht] at habs)
      · exact Or.inl (by rw [abs_of_nonpos ht] at habs; linarith)
    rcases ht with ht | ht
    · exact adJ b false hx ⟨sphere_subset_closedBall hy.1, ht⟩ hxy
    · exact adJ b true hx ⟨sphere_subset_closedBall hy.1, ht⟩ hxy
  rw [f77]
  intro x hx y hy hxy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact adJ false false hx hy hxy
  · exact adJ false true hx hy hxy
  · exact mD false hx hy hxy
  · exact adJ true false hx hy hxy
  · exact adJ true true hx hy hxy
  · exact mD true hx hy hxy
  · exact (mD false hy hx hxy.symm).symm
  · exact (mD true hy hx hxy.symm).symm
  · exact kH hx hy hxy
theorem mOu :
    T.bbu '' aWM (-1 : ℝ) 1 =
      T.surface ∪ aCn (Fin 1) (Fin 2) L (3 / 2) := by
  have kH : T.bbu '' cpy = T.surface := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [T.dIC hx, T.map_eq ⟨dYF x, f78 hx⟩]
      exact (T.parametrization ⟨dYF x, f78 hx⟩).property
    · intro y hy
      let x := T.parametrization.symm ⟨y, hy⟩
      have byb : ((x : V1 × V2).2, (x : V1 × V2).1 0) ∈ cpy := by
        refine ⟨x.property.2, abs_le.mp ?_⟩
        exact (norm_le_pi_norm (x : V1 × V2).1 0).trans
          (mem_closedBall_zero_iff.mp x.property.1)
      have hlift : dYF ((x : V1 × V2).2, (x : V1 × V2).1 0) = x := by
        apply Prod.ext
        · funext i
          exact congrArg (x : V1 × V2).1 (Subsingleton.elim 0 i)
        · rfl
      refine ⟨((x : V1 × V2).2, (x : V1 × V2).1 0), byb, ?_⟩
      rw [T.dIC byb, hlift, T.map_eq x]
      exact congrArg Subtype.val (T.parametrization.apply_symm_apply ⟨y, hy⟩)
  have adJ : T.bbu '' (bUZ false ∪ bUZ true) =
      aCn (Fin 1) (Fin 2) L (3 / 2) := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hcap (b : Bool) (hx : x ∈ bUZ b) :
          T.bbu x ∈ aCn (Fin 1) (Fin 2) L (3 / 2) := by
        rw [T.dtW b hx]
        refine ⟨dtX x, ⟨mOx b hx, ?_⟩, rfl⟩
        rw [mem_closedBall_zero_iff]
        change ‖(3 / 2 : ℝ) • x.1‖ ≤ 3 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        have hn := mem_closedBall_zero_iff.mp hx.1
        linarith
      exact hx.elim (hcap false) (hcap true)
    · rintro y ⟨z, hz, rfl⟩
      have q0i : z.1 = fun _ : Fin 1 ↦ z.1 0 :=
        funext fun i ↦ congrArg z.1 (Subsingleton.elim i 0)
      have ht : z.1 0 = -1 ∨ z.1 0 = 1 := by
        have hn := mem_sphere_zero_iff_norm.mp hz.1
        rw [q0i, pi_norm_const, Real.norm_eq_abs] at hn
        rcases le_total 0 (z.1 0) with h | h
        · exact Or.inr (by rwa [abs_of_nonneg h] at hn)
        · exact Or.inl (by rw [abs_of_nonpos h] at hn; linarith)
      have abK : (2 / 3 : ℝ) • z.2 ∈ D := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        have hn := mem_closedBall_zero_iff.mp hz.2
        linarith
      have hlift : dtX ((2 / 3 : ℝ) • z.2, z.1 0) = z := by
        apply Prod.ext
        · exact q0i.symm
        · change (3 / 2 : ℝ) • ((2 / 3 : ℝ) • z.2) = z.2
          rw [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]
      have hx : ((2 / 3 : ℝ) • z.2, z.1 0) ∈ bUZ false ∪ bUZ true := by
        exact ht.elim (fun h ↦ Or.inl ⟨abK, h⟩) (fun h ↦ Or.inr ⟨abK, h⟩)
      refine ⟨((2 / 3 : ℝ) • z.2, z.1 0), hx, ?_⟩
      rcases hx with hx | hx
      · rw [T.dtW false hx, hlift]
      · rw [T.dtW true hx, hlift]
  rw [f77, image_union, adJ, kH, union_comm]
end
end PoincareMT.aY.dID
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
namespace dYE
noncomputable section
def bcR (b : Bool) : ℝ := if b then 3 / 2 else -(3 / 2)
def bUZ (b : Bool) : Set E := D ×ˢ {bcR b}
def cpy : Set E := Q ×ˢ Icc (-(3 / 2 : ℝ)) (3 / 2)
def ehg : E →L[ℝ] (V2 × V1) :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).prod
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ V2 ℝ)
theorem kg7 {x : E} (hx : x ∈ D ×ˢ Icc (-(3 / 2 : ℝ)) (3 / 2)) :
    ehg x ∈ D ×ˢ closedBall (0 : V1) 2 := by
  refine ⟨hx.1, ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  change ‖x.2‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact (abs_le.mpr hx.2).trans (by norm_num)
theorem f77 :
    aWM (-(3 / 2 : ℝ)) (3 / 2) =
      (bUZ false ∪ bUZ true) ∪ cpy := by
  ext x
  simp only [aWM, bUZ, cpy, bcR, Bool.false_eq_true,
    if_false, if_true, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  tauto
variable {L : Submodule ℤ V1} {α : Type*}
  {e : α → Qa (lY (Fin 2) (Fin 1) L) V3}
  (T : dYE L e)
noncomputable def bbu (x : E) : lY (Fin 2) (Fin 1) L :=
  if x.2 = bcR false then T.map false x.1
  else if x.2 = bcR true then T.map true x.1
  else awr (Fin 2) (Fin 1) L (ehg x)
theorem dtW (b : Bool) {x : E} (hx : x ∈ bUZ b) :
    T.bbu x = T.map b x.1 := by
  have ht : x.2 = bcR b := hx.2
  cases b <;> norm_num [bbu, ht, bcR]
theorem dIC {x : E} (hx : x ∈ cpy) :
    T.bbu x = awr (Fin 2) (Fin 1) L (ehg x) := by
  dsimp only [bbu]
  split_ifs with hneg hpos
  · rw [T.brW false x.1 hx.1]
    congr 1
    exact congrArg QuotientAddGroup.mk (funext fun _ ↦ hneg.symm)
  · rw [T.brW true x.1 hx.1]
    congr 1
    exact congrArg QuotientAddGroup.mk (funext fun _ ↦ hpos.symm)
  · rfl
theorem mOs (b : Bool) {x : E} (hx : x ∈ bUZ b) :
    T.bbu x ∈ T.surface b := by
  rw [T.dtW b hx, T.map_eq b ⟨x.1, hx.1⟩]
  exact (T.parametrization b ⟨x.1, hx.1⟩).property
theorem aa0q {x : E} (hx : x ∈ cpy) :
    T.bbu x ∈ frontier (p7 (Fin 2) (Fin 1) L) := by
  rw [T.dIC hx, p7, frontier_prod_univ_eq,
    frontier_closedBall _ one_ne_zero]
  exact ⟨hx.1, mem_univ _⟩
theorem mOt {h : Qa (V2 × V1) V3}
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    InjOn T.bbu (aWM (-(3 / 2 : ℝ)) (3 / 2)) := by
  have hlift : Function.Injective ehg := by
    intro x y hxy
    exact Prod.ext (congrArg (fun z : V2 × V1 ↦ z.1) hxy)
      (congrArg (fun z : V2 × V1 ↦ z.2 0) hxy)
  have hcap (b : Bool) : InjOn T.bbu (bUZ b) := by
    intro x hx y hy hxy
    rw [T.dtW b hx, T.dtW b hy,
      T.map_eq b ⟨x.1, hx.1⟩, T.map_eq b ⟨y.1, hy.1⟩] at hxy
    exact Prod.ext (congrArg Subtype.val ((T.parametrization b).injective
      (Subtype.ext hxy))) (hx.2.trans hy.2.symm)
  have kH : InjOn T.bbu cpy := by
    intro x hx y hy hxy
    rw [T.dIC hx, T.dIC hy] at hxy
    exact hlift (retained.cEw
      (kg7 ⟨sphere_subset_closedBall hx.1, hx.2⟩)
      (kg7 ⟨sphere_subset_closedBall hy.1, hy.2⟩) hxy)
  have mD (b : Bool) {x y : E} (hx : x ∈ bUZ b) (hy : y ∈ cpy)
      (hxy : T.bbu x = T.bbu y) : x = y := by
    have hxb : (T.parametrization b ⟨x.1, hx.1⟩ :
        lY (Fin 2) (Fin 1) L) ∈
          frontier (p7 (Fin 2) (Fin 1) L) := by
      rw [← T.map_eq, ← T.dtW b hx, hxy]
      exact T.aa0q hy
    have hxq := (T.e16 b ⟨x.1, hx.1⟩).mp hxb
    have hxs : x ∈ cpy := by
      refine ⟨hxq, ?_⟩
      have ht : x.2 = bcR b := hx.2
      rw [ht]
      cases b <;> norm_num [bcR]
    exact kH hxs hy hxy
  have hsep {x y : E} (hx : x ∈ bUZ false) (hy : y ∈ bUZ true)
      (hxy : T.bbu x = T.bbu y) : False :=
    Set.disjoint_left.mp T.disjoint (T.mOs false hx)
      (hxy.symm ▸ T.mOs true hy)
  rw [f77]
  intro x hx y hy hxy
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact hcap false hx hy hxy
  · exact (hsep hx hy hxy).elim
  · exact mD false hx hy hxy
  · exact (hsep hy hx hxy.symm).elim
  · exact hcap true hx hy hxy
  · exact mD true hx hy hxy
  · exact (mD false hy hx hxy.symm).symm
  · exact (mD true hy hx hxy.symm).symm
  · exact kH hx hy hxy
theorem mOu :
    T.bbu '' aWM (-(3 / 2 : ℝ)) (3 / 2) =
      (⋃ b, T.surface b) ∪ aCn (Fin 2) (Fin 1) L (3 / 2) := by
  have hcap (b : Bool) : T.bbu '' bUZ b = T.surface b := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact T.mOs b hx
    · intro y hy
      let x := (T.parametrization b).symm ⟨y, hy⟩
      refine ⟨(x, bcR b), ⟨x.property, rfl⟩, ?_⟩
      rw [T.dtW b (x := (x, bcR b)) ⟨x.property, rfl⟩, T.map_eq b x]
      exact congrArg Subtype.val ((T.parametrization b).apply_symm_apply ⟨y, hy⟩)
  have kH : T.bbu '' cpy =
      aCn (Fin 2) (Fin 1) L (3 / 2) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [T.dIC hx]
      refine ⟨ehg x, ⟨hx.1, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      intro i
      exact abs_le.mpr hx.2
    · rintro _ ⟨z, hz, rfl⟩
      have ht : z.2 0 ∈ Icc (-(3/2:ℝ)) (3/2) := by
        exact abs_le.mp ((norm_le_pi_norm z.2 0).trans (mem_closedBall_zero_iff.mp hz.2))
      refine ⟨(z.1, z.2 0), ⟨hz.1, ht⟩, ?_⟩
      rw [T.dIC ⟨hz.1, ht⟩]
      congr 1
      apply Prod.ext
      · rfl
      · funext i
        exact congrArg z.2 (Subsingleton.elim 0 i)
  rw [f77, image_union, image_union, hcap, hcap, kH]
  ext x
  simp only [mem_union, mem_iUnion, Bool.exists_bool]
end
end dYE
end PoincareMT.aY
end
section
open Set Geometry
namespace AddCircle
theorem acZe (p : ℝ) [Fact (0 < p)] (hp : 4 < p)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) :
    ∃ F : (AddCircle p × ℝ) ≃ₜ (AddCircle p × ℝ),
      (∀ s : ℝ, |s| ≤ r → ∀ t : ℝ, |t| ≤ r →
        F ((s : AddCircle p), t) = (((-t : ℝ) : AddCircle p), s)) ∧
      (∀ s : ℝ, |s| ≤ r → ∀ t : ℝ, |t| ≤ r →
        F.symm ((s : AddCircle p), t) = ((t : AddCircle p), -s)) ∧
      (∀ z : AddCircle p × ℝ, R ≤ |z.2| → F z = z) ∧
      MapsTo F (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo F.symm (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      ∀ a b : ℝ,
        let A := (openPartialHomeomorphCoe p a).prod (OpenPartialHomeomorph.refl ℝ)
        let B := (openPartialHomeomorphCoe p b).prod (OpenPartialHomeomorph.refl ℝ)
        A.trans (F.toOpenPartialHomeomorph.trans B.symm) ∈ jz (ℝ × ℝ) := by
  let q := br6 p 2
  let Q := q.prod (OpenPartialHomeomorph.refl ℝ)
  let K := {z : ℝ × ℝ | ‖z‖ ≤ R}
  have hqS : q.source = Ioo (-2) 2 := d0n p (by linarith)
  have hK : IsCompact K := by
    simpa only [K, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : ℝ × ℝ) R
  have hKS : K ⊆ Q.source := by
    intro z hz
    refine ⟨?_, mem_univ _⟩
    rw [hqS]
    have hx : |z.1| ≤ R := (norm_fst_le z).trans hz
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  obtain ⟨H, apQ, bk8, auH⟩ :=
    gZ3.acJA hr hrR
  have cAH : EqOn H id Kᶜ := by
    intro z hz
    exact auH z (le_of_lt (lt_of_not_ge hz))
  obtain ⟨F, hFQ, ayo⟩ := Q.efT H hK hKS cAH
  have lP (s : ℝ) (hs : |s| ≤ r) (t : ℝ) (ht : |t| ≤ r) :
      F ((s : AddCircle p), t) = (((-t : ℝ) : AddCircle p), s) := by
    have hzQ : (s, t) ∈ Q.source := by
      refine ⟨?_, mem_univ _⟩
      rw [hqS]
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
    change F (Q (s, t)) = (((-t : ℝ) : AddCircle p), s)
    rw [hFQ (Q.map_source hzQ)]
    change Q (H (Q.symm (Q (s, t)))) = (((-t : ℝ) : AddCircle p), s)
    rw [Q.left_inv hzQ, bk8 (s, t) (by
      simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using And.intro hs ht)]
    rfl
  have ju (z : AddCircle p × ℝ) (hz : R ≤ |z.2|) : F z = z := by
    by_cases hzQ : z ∈ Q.target
    · rw [hFQ hzQ]
      change Q (H (Q.symm z)) = z
      have hnorm : R ≤ ‖Q.symm z‖ :=
        hz.trans (show |z.2| ≤ ‖Q.symm z‖ from norm_snd_le (Q.symm z))
      rw [auH (Q.symm z) hnorm, Q.right_inv hzQ]
    · apply ayo
      rintro ⟨x, hx, rfl⟩
      exact hzQ (Q.map_source (hKS hx))
  have mx4 (z : AddCircle p × ℝ) (hz : R ≤ |z.2|) : F.symm z = z := by
    apply F.injective
    rw [F.apply_symm_apply, ju z hz]
  have hpres (G : (AddCircle p × ℝ) ≃ₜ (AddCircle p × ℝ))
      (hG : ∀ z : AddCircle p × ℝ, R ≤ |z.2| → G z = z) :
      MapsTo G (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    have hbound : 1 ≤ |(G z).2| := le_of_not_gt (fun h => hn (abs_lt.mp h))
    have he : G z = z := G.injective (hG (G z) (by linarith))
    exact hn (he.symm ▸ hz.2)
  refine ⟨F, lP, ?_, ju, hpres F ju, hpres F.symm mx4, ?_⟩
  · intro s hs t ht
    apply F.injective
    rw [F.apply_symm_apply, lP t ht (-s) (by simpa only [abs_neg] using hs)]
    simp only [neg_neg]
  · intro a b
    let A := (openPartialHomeomorphCoe p a).prod (OpenPartialHomeomorph.refl ℝ)
    let B := (openPartialHomeomorphCoe p b).prod (OpenPartialHomeomorph.refl ℝ)
    have hAQ : A.trans Q.symm ∈ jz (ℝ × ℝ) := by
      dsimp only [A, Q]
      rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl]
      exact fv5 _ _
        (i3I p 2 a)
        (jz ℝ).id_mem
    have hBQ : B.trans Q.symm ∈ jz (ℝ × ℝ) := by
      dsimp only [B, Q]
      rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl]
      exact fv5 _ _
        (i3I p 2 b)
        (jz ℝ).id_mem
    have hAB : A.trans B.symm ∈ jz (ℝ × ℝ) := by
      dsimp only [A, B]
      rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl]
      exact fv5 _ _
        (gfD p a b)
        (jz ℝ).id_mem
    exact Q.eZ2 A B H F
      hK hKS cAH hFQ ayo apQ hAQ hBQ hAB
end AddCircle
end
section
open Set amA
namespace Polygon
theorem acSF {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ B : Qa (ℝ × ℝ) (ℝ × ℝ), q ∈ B.source ∧
      (∀ x ∈ B.source, x ∈ P.boundary ℝ ↔ (B x).2 = 0) ∧
      (∀ x ∈ B.source, x ∈ P.insideᶜ ↔ 0 ≤ (B x).2) ∧
      ∀ x ∈ B.source, x ∈ P.outside ↔ 0 < (B x).2 := by
  obtain ⟨e, δ, hδ, he, oq, ao6⟩ :=
    P.acSG hP hinj hq
  let J := Ioo ((e q).1 - δ) ((e q).1 + δ)
  let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
  let B := e.toOpenPartialHomeomorph.restr U
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  have hsource : B.source = U := by
    simp only [B, OpenPartialHomeomorph.restr_source' _ _ hU,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter]
  have hqB : q ∈ B.source := by
    rw [hsource]
    change (e q).1 ∈ J ∧ (e q).2 ∈ Ioo (-δ) δ
    rw [he]
    exact ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, neg_lt_zero.mpr hδ, hδ⟩
  have hpair (x : ℝ × ℝ) (hx : x ∈ B.source) :
      x ∈ P.boundary ℝ ↔ (B x).2 = 0 := by
    rw [hsource] at hx
    exact oq x hx
  have abH (hL : e ⁻¹' (J ×ˢ Ioo (-δ) 0) ⊆ P.inside)
      (hR : e ⁻¹' (J ×ˢ Ioo 0 δ) ⊆ P.outside) :
      (∀ x ∈ B.source, x ∈ P.inside ↔ (B x).2 < 0) ∧
      ∀ x ∈ B.source, x ∈ P.outside ↔ 0 < (B x).2 := by
    constructor
    · intro x hx
      have hxU : x ∈ U := hsource ▸ hx
      constructor
      · intro hi
        rcases lt_trichotomy (e x).2 0 with hn | hz | hp
        · exact hn
        · exact False.elim (hi.1 ((oq x hxU).mpr hz))
        · exact False.elim (Set.disjoint_left.mp P.bjK hi
            (hR ⟨hxU.1, hp, hxU.2.2⟩))
      · intro hn
        exact hL ⟨hxU.1, hxU.2.1, hn⟩
    · intro x hx
      have hxU : x ∈ U := hsource ▸ hx
      constructor
      · intro ho
        rcases lt_trichotomy (e x).2 0 with hn | hz | hp
        · exact False.elim (Set.disjoint_left.mp P.bjK
            (hL ⟨hxU.1, hxU.2.1, hn⟩) ho)
        · exact False.elim (ho.1 ((oq x hxU).mpr hz))
        · exact hp
      · intro hp
        exact hR ⟨hxU.1, hp, hxU.2.2⟩
  rcases ao6 with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · obtain ⟨hi, ho⟩ := abH hL hR
    exact ⟨B, hqB, hpair, fun x hx => by
      change x ∉ P.inside ↔ 0 ≤ (B x).2
      rw [hi x hx, not_lt], ho⟩
  · let C := B.transHomeomorph ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))
    have hi (x : ℝ × ℝ) (hx : x ∈ B.source) : x ∈ P.inside ↔ 0 < (B x).2 := by
      have hxU : x ∈ U := hsource ▸ hx
      constructor
      · intro hi
        rcases lt_trichotomy (e x).2 0 with hn | hz | hp
        · exact False.elim (Set.disjoint_left.mp P.bjK hi
            (hL ⟨hxU.1, hxU.2.1, hn⟩))
        · exact False.elim (hi.1 ((oq x hxU).mpr hz))
        · exact hp
      · intro hp
        exact hR ⟨hxU.1, hp, hxU.2.2⟩
    refine ⟨C, hqB, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ P.boundary ℝ ↔ -(B x).2 = 0
      rw [neg_eq_zero]
      exact hpair x hx
    · intro x hx
      change x ∉ P.inside ↔ 0 ≤ -(B x).2
      rw [hi x hx, not_lt, neg_nonneg]
    · intro x hx
      change x ∈ P.outside ↔ 0 < -(B x).2
      rw [neg_pos]
      have hxU : x ∈ U := hsource ▸ hx
      constructor
      · intro ho
        rcases lt_trichotomy (e x).2 0 with hn | hz | hp
        · exact hn
        · exact False.elim (ho.1 ((oq x hxU).mpr hz))
        · exact False.elim (Set.disjoint_left.mp P.bjK
            (hR ⟨hxU.1, hp, hxU.2.2⟩) ho)
      · intro hn
        exact hL ⟨hxU.1, hxU.2.1, hn⟩
theorem acSH {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (q : P.boundary ℝ) :
    ∃ c : Qa (P.boundary ℝ × Ico (0 : ℝ) 1)
      (Set.compl (P.inside : Set (ℝ × ℝ))),
      aeM q ∈ c.source ∧
      ∀ (a : P.boundary ℝ), aeM a ∈ c.source →
        (c (aeM a) : ℝ × ℝ) = (a : ℝ × ℝ) := by
  have hsub : P.boundary ℝ ⊆ (P.inside)ᶜ := fun _ hb hi => hi.1 hb
  obtain ⟨B, hq, hpair, kH, _⟩ := P.acSF hP hinj q.property
  obtain ⟨c, hc, hbase⟩ := gWb B hsub hpair kH q hq
  exact ⟨c, hc, fun a ha => congrArg Subtype.val (hbase a ha)⟩
theorem acSI {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) :
    ∃ U : Set (Set.compl (P.inside : Set (ℝ × ℝ))), IsOpen U ∧
      Set.range (Set.inclusion (show P.boundary ℝ ⊆ Set.compl (P.inside : Set (ℝ × ℝ)) from
        fun _ hb hi => hi.1 hb)) ⊆ U ∧
      ∃ c : (P.boundary ℝ × Ico (0 : ℝ) 1) ≃ₜ U,
        ∀ a, (c (aeM a) : Set.compl (P.inside : Set (ℝ × ℝ))) =
          Set.inclusion (show P.boundary ℝ ⊆ Set.compl (P.inside : Set (ℝ × ℝ)) from
            fun _ hb hi => hi.1 hb) a := by
  let hsub : P.boundary ℝ ⊆ Set.compl (P.inside : Set (ℝ × ℝ)) := fun _ hb hi => hi.1 hb
  let i : P.boundary ℝ → Set.compl (P.inside : Set (ℝ × ℝ)) := Set.inclusion hsub
  have acSJ : Function.Injective i := by
    intro a b hab
    exact (Set.inclusion_injective hsub) hab
  have hlocal : ∀ a : P.boundary ℝ,
      ∃ c : Qa (P.boundary ℝ × Ico (0 : ℝ) 1)
          (Set.compl (P.inside : Set (ℝ × ℝ))),
        aeM a ∈ c.source ∧ ∀ b, aeM b ∈ c.source → c (aeM b) = i b := by
    intro a
    obtain ⟨c, hc, hb⟩ := P.acSH hP hinj a
    exact ⟨c, hc, fun b hcb => Subtype.ext (hb b hcb)⟩
  obtain ⟨eb⟩ := P.blL hP hinj
  let z : Circle := Classical.choice inferInstance
  letI : Nonempty (P.boundary ℝ) := ⟨eb.symm z⟩
  letI : CompactSpace (P.boundary ℝ) :=
    isCompact_iff_compactSpace.mp P.bJ6
  obtain ⟨U, hU, hUi, c, hc⟩ := amA.e3L
    i acSJ hlocal
  exact ⟨U, hU, hUi, c, hc⟩
end Polygon
end
section
open Set Geometry
namespace eko
theorem acMD
    (p : ℝ) [Fact (0 < p)] {d : ℝ} (hd : 0 < d) (a8Z : d < p / 2)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ((AddCircle p × AddCircle p) × AddCircle p) → F)
    (hf : IsLocalHomeomorphOn f (cqe p d))
    (asx : ∀ a b c : ℝ,
      let T := ((AddCircle.openPartialHomeomorphCoe p a).prod
        (AddCircle.openPartialHomeomorphCoe p b)).prod (AddCircle.openPartialHomeomorphCoe p c)
      k7 (f ∘ T) (T.source ∩ T ⁻¹' cqe p d)) :
    let q := AddCircle.bRf p 0
    ∃ g : ((AddCircle p × AddCircle p) × AddCircle p) → F,
      IsLocalHomeomorphOn g {q}ᶜ ∧ EqOn g f (cqe p (d / 2)) ∧
      ∀ a b c : ℝ,
        let T := ((AddCircle.openPartialHomeomorphCoe p a).prod
          (AddCircle.openPartialHomeomorphCoe p b)).prod (AddCircle.openPartialHomeomorphCoe p c)
        k7 (g ∘ T) (T.source ∩ T ⁻¹' {q}ᶜ) := by
  let Q := AddCircle.bRf p
  let K := {x : ayp.Ambient | ‖x‖ ≤ p / 2 - d / 2}
  have hRB : p / 2 - d / 2 < p / 2 := by linarith
  have hK : IsCompact K := by
    simpa only [K, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : ayp.Ambient) (p / 2 - d / 2)
  have hKS : K ⊆ Q.source := rGU p hRB
  obtain ⟨H, C, hHS, hHT, apQ, hC, cv2, ejd, bM2, m6t⟩ :=
    acKJ p hd a8Z
  have hsource : H.source = Q.source \ {0} := by
    rw [hHS, AddCircle.e4t]
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, mem_sdiff, mem_singleton_iff,
      norm_pos_iff, and_comm]
  have htarget : H.target ⊆ Q.source := by
    intro x hx
    rw [hHT] at hx
    rw [AddCircle.e4t]
    exact hx.2
  have himage : Q '' H.target ⊆ cqe p d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hHT] at hx
    exact (kug p hd a8Z hx.2).mpr hx.1
  have abY : (Q '' K)ᶜ ⊆ cqe p d :=
    rGV p hd a8Z (by linarith)
  have hFQ : k7 (f ∘ Q) (Q.source ∩ Q ⁻¹' cqe p d) :=
    AddCircle.acME p
      f (cqe p d) (asx 0 0 0)
  refine ⟨f ∘ C, hf.comp hC cv2, ?_, ?_⟩
  · intro z hz
    exact congrArg f (m6t hz)
  · intro a b c
    let T := ((AddCircle.openPartialHomeomorphCoe p a).prod
      (AddCircle.openPartialHomeomorphCoe p b)).prod (AddCircle.openPartialHomeomorphCoe p c)
    have hTQ : k7 (T.trans Q.symm) (T.trans Q.symm).source :=
      (aTW ayp.Ambient (T.trans Q.symm)).mp
        (AddCircle.acMF p a b c) |>.1
    have hH : k7 H H.source :=
      (aTW ayp.Ambient H).mp apQ |>.1
    exact Q.acMG H T hK hKS
      hsource htarget hH hTQ C ejd bM2 himage abY f hFQ (asx a b c)
end eko
end
section
open Set Geometry
namespace wZ
theorem abOp {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (a8Z : d < (4 * L) / 2) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    let Q := AddCircle.b75 (4 * L)
    let K := {x : ℝ × ℝ | ‖x‖ ≤ (4 * L) / 2 - d / 2}
    ∃ (H : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (C : (AddCircle (4 * L) × AddCircle (4 * L)) →
        (AddCircle (4 * L) × AddCircle (4 * L))),
      H.source = {x | ‖x‖ ∈ Ioo 0 ((4 * L) / 2)} ∧
      H.target = {x | ‖x‖ ∈ Ioo ((4 * L) / 2 - d) ((4 * L) / 2)} ∧
      H ∈ jz (ℝ × ℝ) ∧
      IsLocalHomeomorphOn C {Q 0}ᶜ ∧ MapsTo C {Q 0}ᶜ (cdn L d) ∧
      EqOn C (Q.symm.trans (H.trans Q)) (Q.symm.trans (H.trans Q)).source ∧
      EqOn C id (Q '' K)ᶜ ∧ EqOn C id (cdn L (d / 2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let Q := AddCircle.b75 (4 * L)
  let K := {x : ℝ × ℝ | ‖x‖ ≤ (4 * L) / 2 - d / 2}
  have hR : 0 < (4 * L) / 2 - d / 2 := by linarith
  have hRB : (4 * L) / 2 - d / 2 < (4 * L) / 2 := by linarith
  obtain ⟨H, hHS, hHT, apQ, auH⟩ :=
    aJT.acNn
      (r := (4 * L) / 2 - d) (R := (4 * L) / 2 - d / 2) (B := (4 * L) / 2)
      (by linarith) (by linarith) hRB
  have hK : IsCompact K := by
    simpa only [K, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : ℝ × ℝ) ((4 * L) / 2 - d / 2)
  have hKS : K ⊆ Q.source :=
    AddCircle.m6s (4 * L) hRB
  have hzero : (0 : ℝ × ℝ) ∈ K := by
    change ‖(0 : ℝ × ℝ)‖ ≤ (4 * L) / 2 - d / 2
    simpa only [norm_zero] using hR.le
  have hsource : H.source = Q.source \ {0} := by
    rw [hHS, AddCircle.fxQ]
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, mem_sdiff, mem_singleton_iff,
      norm_pos_iff, and_comm]
  have htarget : H.target ⊆ Q.source := by
    intro x hx
    rw [hHT] at hx
    rw [AddCircle.fxQ]
    exact hx.2
  have nT : EqOn H id (Q.source \ K) := by
    intro x hx
    apply auH
    have hxB : ‖x‖ < (4 * L) / 2 := by
      simpa only [Q, AddCircle.fxQ, mem_ofPred_eq] using hx.1
    have hxR : (4 * L) / 2 - d / 2 < ‖x‖ := lt_of_not_ge hx.2
    exact ⟨hxR.le, hxB.le⟩
  have himage : Q '' H.target ⊆ cdn L d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hHT] at hx
    exact (koi hL hd a8Z hx.2).mpr hx.1
  have abY : (Q '' K)ᶜ ⊆ cdn L d :=
    rlH hL hd a8Z (by linarith)
  obtain ⟨C, hC, cv2, ejd, bM2⟩ :=
    Q.rGW H hK hKS hzero hsource htarget nT himage abY
  refine ⟨H, C, hHS, hHT, apQ, hC, cv2, ejd, bM2, ?_⟩
  exact bM2.mono (acNB hL
    (by linarith : 0 < d / 2) (by linarith) le_rfl)
end wZ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "D" => dO.oN
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem aaoo
    {r : ℝ} (hr : 0 < r) (f : V → V)
    (hf : fF f (Icc (-r) r ×ˢ I))
    (hi : InjOn f (Icc (-r) r ×ˢ I))
    (hup : ∀ z ∈ Icc (-r) r ×ˢ I, 0 ≤ (f z).2)
    (rP : ∀ c ∈ Icc (-r) r, (f (c, 0)).2 = 0 ∧ (f (c, 1)).2 = 0)
    {S : Set V} (hS : ∀ z ∈ Icc (-r) r ×ˢ I, f z ∈ S ↔ z.1 = 0)
    {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hPu : ∀ i, 0 ≤ (P i).2)
    (fq : P.boundary ℝ = ((fun t : ℝ => f (0, t)) '' I) ∪
      segment ℝ (f (0, 0)) (f (0, 1)))
    (horder : (f (0, 0)).1 < (f (0, 1)).1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c ∈ Ioo (-r) r ∧ |c| < ε ∧ c ≠ 0 ∧
      (f (c, 0)).1 < (f (0, 0)).1 ∧
      (f (0, 0)).1 < (f (0, 1)).1 ∧ (f (0, 1)).1 < (f (c, 1)).1 ∧
      fF (fun t : ℝ => f (c, t)) I ∧
      InjOn (fun t : ℝ => f (c, t)) I ∧
      c8 ℝ ((fun t : ℝ => f (c, t)) '' I) {f (c, 0), f (c, 1)} ∧
      ((fun t : ℝ => f (c, t)) '' I) ∩ Z = {f (c, 0), f (c, 1)} ∧
      Disjoint ((fun t : ℝ => f (c, t)) '' I) S := by
  classical
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hIc : Ioo (-r) r ⊆ Icc (-r) r := Ioo_subset_Icc_self
  have h01 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  let B : ℝ → Set V := fun c => (fun t : ℝ => f (c, t)) '' I
  let a : ℝ → V := fun c => f (c, 0)
  let b : ℝ → V := fun c => f (c, 1)
  have fsY (c : ℝ) (hc : c ∈ Icc (-r) r) :
      fF (fun t : ℝ => f (c, t)) I ∧
      InjOn (fun t : ℝ => f (c, t)) I ∧ c8 ℝ (B c) {a c, b c} := by
    have hI := aa2 (show (0 : ℝ) < 1 by norm_num)
    have hcopy := hI
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
    let line : ℝ →ᴬ[ℝ] V :=
      (ContinuousAffineMap.const ℝ ℝ c).prod (ContinuousAffineMap.id ℝ ℝ)
    have w8 : fF line I :=
      ⟨K, hK, hKs, K.wY line⟩
    have hfc : fF (fun t : ℝ => f (c, t)) I :=
      hf.comp w8 (fun t ht => ⟨hc, ht⟩)
    have hic : InjOn (fun t : ℝ => f (c, t)) I := by
      intro t ht u hu htu
      exact congrArg Prod.snd (hi ⟨hc, ht⟩ ⟨hc, hu⟩ htu)
    refine ⟨hfc, hic, ?_⟩
    simpa only [image_pair] using hI.image hfc hic
  have mo (z : V) (hz : z ∈ Ioo (-r) r ×ˢ Ioo (0 : ℝ) 1) :
      0 < (f z).2 := by
    have hmap : f '' (Icc (-r) r ×ˢ I) ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_univ _, hup x hx⟩
    have hfi := hf.ciM rfl hi
      (show z ∈ interior (Icc (-r) r ×ˢ I) by
        simpa only [interior_prod_eq, interior_Icc] using hz)
    have h := interior_mono hmap hfi
    rw [interior_prod_eq, interior_univ, interior_Ici] at h
    exact h.2
  have mJ (c : ℝ) (hc : c ∈ Ioo (-r) r) : B c ∩ Z = {a c, b c} := by
    ext y
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hy0⟩
      by_cases ht0 : t = 0
      · exact Or.inl (by subst t; rfl)
      by_cases ht1 : t = 1
      · exact Or.inr (by subst t; rfl)
      have hp := mo (c, t) ⟨hc,
        lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      exact (hp.ne' hy0).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, h01, rfl⟩, (rP c (hIc hc)).1⟩
      · exact ⟨⟨1, h11, rfl⟩, (rP c (hIc hc)).2⟩
  have htrace (t : ℝ) (ht : t ∈ I) :
      Qg (fun c => (f (c, t)).1) (Icc (-r) r) :=
    continuous_fst.continuousOn.comp
      (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun c hc => ⟨hc, ht⟩)) (fun _ _ => mem_univ _)
  have aayp : InjOn (fun c => (a c).1) (Icc (-r) r) := by
    intro c hc d hd hcd
    have hpair : f (c, 0) = f (d, 0) :=
      Prod.ext hcd ((rP c hc).1.trans (rP d hd).1.symm)
    exact congrArg Prod.fst (hi ⟨hc, h01⟩ ⟨hd, h01⟩ hpair)
  have mHn (c : ℝ) (hc : c ∈ Icc (-r) r) : ∀ z ∈ B c, 0 ≤ z.2 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hup (c, t) ⟨hc, ht⟩
  have hBS (c : ℝ) (hc : c ∈ Icc (-r) r) (hc0 : c ≠ 0) : Disjoint (B c) S := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hs
    exact hc0 ((hS (c, t) ⟨hc, ht⟩).mp hs)
  have hAS : B 0 ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hS (0, t) ⟨hIc h0, ht⟩).mpr rfl
  have hclosed : IsClosed (B 0) :=
    (isCompact_Icc.image_of_continuousOn (fsY 0 (hIc h0)).1.continuousOn).isClosed
  obtain ⟨c, hc, hcε, hc0, hac, huv, hbc, hball, _⟩ :=
    P.aayq hP hPi hPu fq hclosed (mJ 0 h0)
      hr B a b (htrace 0 h01) aayp (htrace 1 h11) rfl rfl horder
      (fun c hc hc0 => ⟨(fsY c (hIc hc)).2.2, mJ c hc, mHn c (hIc hc),
        (hBS c (hIc hc) hc0).symm.mono_left hAS⟩) hε
  exact ⟨c, hc, hcε, hc0, hac, huv, hbc, (fsY c (hIc hc)).1,
    (fsY c (hIc hc)).2.1, hball, mJ c hc, hBS c (hIc hc) hc0⟩
end PoincareMT.aY
end
section
set_option maxHeartbeats 800000
open Set Metric Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaLa
    {X ι κ : Type*} [Qb X] [T2Space X] [Fintype κ] [Qi κ]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qf R) (he : j3 e R)
    (B : κ → Set X) (sB : ∀ i, oG e (B i))
    (hBR : ∀ i, B i ⊆ frontier R)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L : SimplicialComplex ℝ (t → ℝ × V3)) (H : R ≃ₜ K.space)
      (C : SimplicialComplex ℝ ((t → ℝ × V3) × (κ → ℝ))),
      Qe F ∧
      (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
      InjOn F R ∧ K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      (∀ z : K.space, F (H.symm z) = (z : t → ℝ × V3)) ∧
      (∀ x : R, (H x : t → ℝ × V3) ∈ L.space ↔ (x : X) ∈ frontier R) ∧
      (∀ x ∈ R, ∃ (j : ι) (V : Set X) (a : (t → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
      (∀ i, F '' B i ⊆ L.space) ∧
      (∀ i, ∃ Q : B i ≃ₜ (lift '' (F '' B i) : Set ((t → ℝ × V3) × (κ → ℝ))),
        ∀ x : B i, (Q x : (t → ℝ × V3) × (κ → ℝ)) = lift (F x)) ∧
      (∀ i, c8 V3 (cap i (F '' B i)) (lift '' (F '' B i))) ∧
      (∀ i, cap i (F '' B i) ∩ lift '' K.space = lift '' (F '' B i)) ∧
      Pairwise (fun i j => Disjoint (cap i (F '' B i)) (cap j (F '' B j))) ∧
      C.faces.Finite ∧ C.space = lift '' K.space ∪ ⋃ i, cap i (F '' B i) := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨t, F, K, L, H, hFc, hF, hK, hLK, hL, hKs, hLs, hHF, hbound, r8⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hR he.halfspace
  have awv : InjOn F R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))))
  have gSD (i : κ) : B i ⊆ R := (hBR i).trans hR.isClosed.frontier_subset
  have hBSK (i : κ) : F '' B i ⊆ K.space := by
    rw [hKs]
    exact image_mono (gSD i)
  have aaLc : Pairwise (fun i j => Disjoint (F '' B i) (F '' B j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hFx⟩ ⟨y, hy, hFy⟩
    have hxy : x = y := awv (gSD i hx) (gSD j hy) (hFx.trans hFy.symm)
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  have u7 (i : κ) := (sB i).iOB
    F hF (awv.mono (gSD i)) rfl
  choose P hP dkb using u7
  have cW : sphere (0 : V3) 1 = frontier (closedBall (0 : V3) 1) :=
    (frontier_closedBall _ one_ne_zero).symm
  let D (i : κ) := (P i).symm.trans (Homeomorph.setCongr cW)
  have hD (i : κ) : (D i).f8 := (hP i).symm.setCongr rfl cW
  have hne (i : κ) : (F '' B i).Nonempty := by
    obtain ⟨x, hx⟩ := (show (sphere (0 : V3) 1).Nonempty from
      NormedSpace.sphere_nonempty.mpr zero_le_one)
    exact ⟨P i ⟨x, hx⟩, (P i ⟨x, hx⟩).property⟩
  obtain ⟨hball, hinter, e1D, C, hC, hCs⟩ :=
    aaKO K hK (fun i => F '' B i) hBSK aaLc
      D hD hne (isCompact_closedBall _ _) (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  refine ⟨t, F, K, L, H, C, hFc, hF, awv, hK, hLK, hL, hKs, hLs,
    hHF, ?_, hbound, r8, ?_, ?_, hball, hinter, e1D, hC, hCs⟩
  · intro z
    rw [← hHF, H.apply_symm_apply]
  · intro i
    rw [hLs]
    exact image_mono (hBR i)
  · intro i
    let : CompactSpace (B i) := isCompact_iff_compactSpace.mp (sB i).isCompact
    let f : X → (t → ℝ × V3) × (κ → ℝ) := fun x => lift (F x)
    have hfc : Qe f := hFc.prodMk continuous_const
    have hfi : InjOn f (B i) := by
      intro x hx y hy hxy
      exact awv (gSD i hx) (gSD i hy) (congrArg Prod.fst hxy)
    let Q0 : B i ≃ₜ f '' B i := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn f (B i) hfi)
      ((hfc.comp continuous_subtype_val).subtype_mk _)
    have himage : f '' B i = lift '' (F '' B i) := (image_image lift F (B i)).symm
    exact ⟨Q0.trans (Homeomorph.setCongr himage), fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaKD
    {E G X ι α : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q R : Set X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : Q ≃ₜ K.space) (F : X → E) (hRQ : R ⊆ Q)
    (hHF : ∀ x : Q, (H x : E) = F x)
    (r8 : ∀ x ∈ Q, ∃ (i : ι) (V : Set X) (a : E →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V)
    {W : Set (E × G)} (atlas : α → Qa W V3)
    (hrep : ∀ i, ∃ g : V3 → E × G, fF g (closedBall (0 : V3) 1) ∧
      (atlas i).target ⊆ interior (closedBall (0 : V3) 1) ∧
      ∀ y ∈ (atlas i).target, ((atlas i).symm y : E × G) = g y)
    {S : Set W} (s : oG atlas S)
    (hret : S ⊆ (Subtype.val : W → E × G) ⁻¹' (fun x => (F x,(0 : G))) '' R) :
    ∃ T : Set X, Nonempty (oG e T) ∧ T ⊆ R ∧
      (fun x => (F x,(0 : G))) '' T = (Subtype.val : W → E × G) '' S := by
  classical
  let p : W → E := fun x => (x : E × G).1
  have hp (i : α) : k7 (p ∘ (atlas i).symm) (atlas i).target := by
    obtain ⟨g,hg,hgt,hgv⟩ := hrep i
    let a : E × G →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap
    apply ((hg.postcomp a).c4Q (atlas i).open_target hgt).congr
    intro y hy
    change (g y).1 = ((atlas i).symm y : E × G).1
    exact congrArg Prod.fst (hgv y hy).symm
  have hzero (x : W) (hx : x ∈ S) : (x : E × G).2 = 0 := by
    obtain ⟨y,_,hy⟩ := hret hx
    exact (congrArg Prod.snd hy).symm
  have hpi : InjOn p S := by
    intro x hx y hy hxy
    exact Subtype.ext (Prod.ext hxy ((hzero x hx).trans (hzero y hy).symm))
  have hNK : p '' S ⊆ K.space := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := hret hy
    have hval : p y = F x := (congrArg Prod.fst hxy).symm
    rw [hval,←hHF ⟨x,hRQ hx⟩]
    exact (H ⟨x,hRQ hx⟩).property
  obtain ⟨A,hA,_⟩ := s.iOB p hp hpi rfl
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (sphere (0 : V3) 1).Nonempty)
  let y : S := s.parametrization ⟨z,hz⟩
  let x₀ : Q := H.symm ⟨p y,hNK ⟨y,y.property,rfl⟩⟩
  obtain ⟨g,_,hgv,hg⟩ := c4w e K hK H F subset_rfl x₀ hHF r8
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hEq : H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ :=
      Subtype.ext ((hgv ⟨x,hx⟩).symm.trans (hxy.trans (hgv ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hEq)
  have hreal (x : Q) : (g (F x) : X) = x := by
    rw [←hHF x,hgv (H x),H.symm_apply_apply]
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hgv ⟨z,hz⟩,←hHF (H.symm ⟨z,hz⟩),H.apply_symm_apply]
  let T := (fun z => (g z : X)) '' (p '' S)
  have hT : T ⊆ R := by
    rintro _ ⟨z,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨v,hv,hvx⟩ := hret hx
    have hpx : p x = F v := (congrArg Prod.fst hvx).symm
    change (g (p x) : X) ∈ R
    rw [hpx,hreal ⟨v,hRQ hv⟩]
    exact hv
  refine ⟨T,eBz K hg hgi hNK A.symm hA.symm,hT,?_⟩
  ext v
  constructor
  · rintro ⟨_,⟨z,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    change (x : E × G) = (F (g (p x)),0)
    rw [hFg _ (hNK ⟨x,hx,rfl⟩)]
    exact Prod.ext rfl (hzero x hx)
  · rintro ⟨x,hx,rfl⟩
    refine ⟨g (p x),⟨p x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    change (F (g (p x)),(0 : G)) = (x : E × G)
    rw [hFg _ (hNK ⟨x,hx,rfl⟩)]
    exact Prod.ext rfl (hzero x hx).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaZa
    {X E F ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {S R : Set X} {M : Set E} {Q : Set F}
    (s : oG e S) (hSR : S ⊆ R)
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : R ≃ₜ M) (hG : ∀ x : R, (G x : E) = f x)
    (C : M ≃ₜ Q) (hC : C.f8) :
    ∃ H : ((fun x : R => (C (G x) : F)) ''
        ((Subtype.val : R → X) ⁻¹' S)) ≃ₜ frontier (closedBall (0 : V3) 1),
      H.f8 := by
  have hfi : InjOn f R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hG ⟨x, hx⟩).trans (hxy.trans (hG ⟨y, hy⟩).symm))))
  obtain ⟨P, hP, _⟩ := s.iOB f hf (hfi.mono hSR) rfl
  obtain ⟨g, hg, hCg⟩ := hC
  obtain ⟨p, hp, hPp⟩ := hP
  have hpM : MapsTo p (sphere (0 : V3) 1) M := by
    intro x hx
    rw [← hPp ⟨x, hx⟩]
    obtain ⟨y, hy, hfy⟩ := (P ⟨x, hx⟩).property
    exact hfy ▸ (hG ⟨y, hSR hy⟩ ▸ (G ⟨y, hSR hy⟩).property)
  have hgi : InjOn g M := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (C.injective (Subtype.ext
      ((hCg ⟨x, hx⟩).trans (hxy.trans (hCg ⟨y, hy⟩).symm))))
  have hpi : InjOn p (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (P.injective (Subtype.ext
      ((hPp ⟨x, hx⟩).trans (hxy.trans (hPp ⟨y, hy⟩).symm))))
  obtain ⟨H, hH, _⟩ := (hg.comp hp hpM).akI
    (hgi.comp hpi hpM)
  have himage : (g ∘ p) '' sphere (0 : V3) 1 =
      (fun x : R => (C (G x) : F)) '' ((Subtype.val : R → X) ⁻¹' S) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hfy⟩ := (P ⟨x, hx⟩).property
      refine ⟨⟨y, hSR hy⟩, hy, ?_⟩
      change (C (G ⟨y, hSR hy⟩) : F) = g (p x)
      rw [hCg, hG]
      exact congrArg g (hfy.trans (hPp ⟨x, hx⟩))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := P.surjective ⟨f x, mem_image_of_mem f hx⟩
      refine ⟨y, y.property, ?_⟩
      change g (p y) = (C (G x) : F)
      rw [hCg, hG, ← hPp y, hy]
  exact ⟨(Homeomorph.setCongr himage.symm).trans
      (H.symm.trans (Homeomorph.setCongr (frontier_closedBall _ one_ne_zero).symm)),
    hH.symm.setCongr himage (frontier_closedBall _ one_ne_zero).symm⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry.dYx
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
abbrev cube : Set V3 := closedBall 0 1
abbrev rim : Set V3 := sphere 0 1
abbrev interval : Set ℝ := Icc 0 1
abbrev carrier : Set (V3 × ℝ) := rim ×ˢ interval
abbrev cap (b : Bool) : Set (V3 × ℝ) := cube ×ˢ {if b then 1 else 0}
abbrev bUW (b : Bool) : Set (V3 × ℝ) := rim ×ˢ {if b then 1 else 0}
abbrev box : Set (V3 × ℝ) := cube ×ˢ interval
abbrev boundary : Set (V3 × ℝ) := carrier ∪ (cube ×ˢ {0, 1})
private theorem qZO (b : Bool) : cap b ⊆ boundary := by
  intro x hx
  exact Or.inr ⟨hx.1, by cases b; exact Or.inl hx.2; exact Or.inr hx.2⟩
private theorem kgS : boundary ⊆ box := by
  rintro x (hx | hx)
  · exact ⟨sphere_subset_closedBall hx.1, hx.2⟩
  · refine ⟨hx.1, ?_⟩
    rcases hx.2 with h | h <;> rw [h] <;> norm_num
private theorem qZP (b : Bool) :
    boundary \ (cap b \ bUW b) = carrier ∪ cap (!b) := by
  ext x
  cases b <;>
    simp only [boundary, carrier, cap, bUW, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true, mem_sdiff, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff]
  all_goals
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact Or.inl hx
      · by_cases h : x.1 ∈ rim
        · exact Or.inl ⟨h, by rcases hx.2 with h | h <;> rw [h] <;> norm_num⟩
        · right
          rcases hx.2 with h0 | h1
          all_goals first | exact ⟨hx.1, ‹_›⟩ | exact (hn ⟨⟨hx.1, ‹_›⟩, fun hc => h hc.1⟩).elim
    · rintro (hx | hx)
      · exact ⟨Or.inl hx, fun h => h.2 ⟨hx.1, h.1.2⟩⟩
      · refine ⟨Or.inr ⟨hx.1, ?_⟩, ?_⟩
        · first | exact Or.inl hx.2 | exact Or.inr hx.2
        · intro h
          have := hx.2.symm.trans h.1.2
          norm_num at this
theorem aaYz :
    ∃ (A r : Bool → Set V4)
      (H : carrier ≃ₜ (aSp.sphere \ ⋃ b, A b \ r b : Set V4)),
      (∀ b, c8 V3 (A b) (r b)) ∧
      (∀ b, A b ⊆ aSp.sphere) ∧
      Pairwise (fun b c => Disjoint (A b) (A c)) ∧
      (∀ b, IsOpen ((Subtype.val : aSp.sphere → V4) ⁻¹' (A b \ r b))) ∧
      H.f8 ∧
      ∀ x : carrier, (x : V3 × ℝ).2 ∈ ({0, 1} : Set ℝ) ↔
        (H x : V4) ∈ ⋃ b, r b := by
  classical
  have hc : c8 V3 cube rim := arl
  have hi := aa2 (show (0 : ℝ) < 1 by norm_num)
  have hb : c8 (V3 × ℝ) box boundary := hc.prod hi
  let l : (V3 × ℝ) ≃L[ℝ] V4 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨C, hC, hmark⟩ := hb.aXz l
  obtain ⟨f, hf, hval⟩ := hC
  have hfi : InjOn f box := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (C.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hbd : f '' boundary = aSp.sphere := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [← hval ⟨x, kgS hx⟩]
      exact (hmark _).mp hx
    · intro y hy
      let y' : closedBall (0 : V4) 1 := ⟨y, isClosed_closedBall.frontier_subset hy⟩
      refine ⟨C.symm y', (hmark _).mpr ?_, ?_⟩
      · simpa using hy
      · rw [← hval, C.apply_symm_apply]
  let A : Bool → Set V4 := fun b => f '' cap b
  let r : Bool → Set V4 := fun b => f '' bUW b
  have hcap (b : Bool) : cap b ⊆ box := (qZO b).trans kgS
  have lW (b : Bool) : bUW b ⊆ cap b := prod_mono sphere_subset_closedBall subset_rfl
  have hA (b : Bool) : c8 V3 (A b) (r b) :=
    (hc.prod_singleton (if b then (1 : ℝ) else 0)).aqT hf (hcap b) hfi
  have hAS (b : Bool) : A b ⊆ aSp.sphere := by
    rw [← hbd]
    exact image_mono (qZO b)
  have himage (s t : Set (V3 × ℝ)) (hs : s ⊆ box) (ht : t ⊆ box) :
      f '' (s \ t) = f '' s \ f '' t := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzx⟩
      exact hx.2 (hfi (ht hz) (hs hx.1) hzx ▸ hz)
    · rintro y ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun ht => hn ⟨x, ht, rfl⟩⟩, rfl⟩
  have hcompl (b : Bool) :
      aSp.sphere \ (A b \ r b) = f '' (carrier ∪ cap (!b)) := by
    rw [← qZP b, himage boundary (cap b \ bUW b)
      kgS (sdiff_subset.trans (hcap b)), hbd,
      himage (cap b) (bUW b) (hcap b) ((lW b).trans (hcap b))]
  have hdis : Pairwise (fun b c => Disjoint (A b) (A c)) := by
    intro b c hbc
    rw [disjoint_left]
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz := hfi (hcap b hx) (hcap c hz) (hxy.trans hzy.symm)
    have ht := hx.2.symm.trans ((congrArg Prod.snd hxz).trans hz.2)
    cases b <;> cases c <;> simp_all
  have ho (b : Bool) :
      IsOpen ((Subtype.val : aSp.sphere → V4) ⁻¹' (A b \ r b)) := by
    have hcompact : Qf (carrier ∪ cap (!b)) :=
      (isCompact_sphere (0 : V3) 1 |>.prod isCompact_Icc).union
        (isCompact_closedBall (0 : V3) 1 |>.prod isCompact_singleton)
    have hsub : carrier ∪ cap (!b) ⊆ box :=
      union_subset (prod_mono sphere_subset_closedBall subset_rfl) (hcap (!b))
    have hclosed := (hcompact.image_of_continuousOn (hf.continuousOn.mono hsub)).isClosed
    have heq : (Subtype.val : aSp.sphere → V4) ⁻¹' (A b \ r b) =
        ((Subtype.val : aSp.sphere → V4) ⁻¹' f '' (carrier ∪ cap (!b)))ᶜ := by
      ext y
      rw [← hcompl]
      simp only [mem_preimage, mem_compl_iff, mem_sdiff, y.property, true_and, not_not]
    rw [heq]
    exact (hclosed.preimage continuous_subtype_val).isOpen_compl
  have htarget : f '' carrier = aSp.sphere \ ⋃ b, A b \ r b := by
    have hsrc : boundary \ ⋃ b, cap b \ bUW b = carrier := by
      have heq : (⋃ b, cap b \ bUW b) =
          (cap true \ bUW true) ∪ (cap false \ bUW false) := by
        ext x
        simp [Bool.exists_bool, or_comm]
      rw [heq, ← sdiff_sdiff, qZP]
      ext x
      simp only [carrier, cap, bUW, Bool.not_true, Bool.false_eq_true,
        ite_false, mem_sdiff, mem_union, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hx | hx, hn⟩
        · exact hx
        · exact ⟨by by_contra h; exact hn ⟨hx, fun hr => h hr.1⟩,
            by rw [hx.2]; norm_num⟩
      · exact fun hx => ⟨Or.inl hx, fun h => h.2 ⟨hx.1, h.1.2⟩⟩
    rw [← hsrc, himage boundary (⋃ b, cap b \ bUW b) kgS
      (iUnion_subset fun b => sdiff_subset.trans (hcap b)), hbd, image_iUnion]
    congr 1
    apply iUnion_congr
    intro b
    exact himage (cap b) (bUW b) (hcap b) ((lW b).trans (hcap b))
  obtain ⟨K, hK, hKs⟩ := PoincareMT.aY.a2d (ι := Fin 3)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hi
  obtain ⟨L, hL, hLs, _⟩ := K.bwJ J hK hJ
  have hLc : L.space = carrier := by simpa [hKs, hJs] using hLs
  have hfc : fF f carrier := by
    rw [← hLc]
    exact hf.restrict L hL (hLc.subset.trans (prod_mono sphere_subset_closedBall subset_rfl))
  obtain ⟨D, hD, bvi⟩ := hfc.akI
    (hfi.mono (prod_mono sphere_subset_closedBall subset_rfl))
  let H := D.trans (Homeomorph.setCongr htarget)
  refine ⟨A, r, H, hA, hAS, hdis, ho, hD.setCongr rfl htarget, ?_⟩
  intro x
  change (x : V3 × ℝ).2 ∈ ({0, 1} : Set ℝ) ↔ (D x : V4) ∈ ⋃ b, r b
  rw [bvi]
  constructor
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨false, x, ⟨x.property.1, hx⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨true, x, ⟨x.property.1, hx⟩, rfl⟩
  · intro hx
    obtain ⟨b, z, hz, hzx⟩ := mem_iUnion.mp hx
    have heq := hfi ((lW b).trans (hcap b) hz)
      ⟨sphere_subset_closedBall x.property.1, x.property.2⟩ hzx
    have ht := (congrArg Prod.snd heq).symm.trans hz.2
    cases b
    · exact Or.inl ht
    · exact Or.inr ht
end Geometry.dYx
end
section
open Set Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aapu
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E) (side : Bool)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) {inner : Set E}
    (hinner : ∀ x ∈ inner, A x = 0)
    (lW : (fun t => τ ((0, if side then 1 / 2 else -1 / 2), t)) ''
      Icc 0 β ⊆ inner)
    (hzero : ∀ x ∈ oN ×ˢ Icc 0 β,
      A (τ x) = 0 ↔ x.1.1 = 0)
    (ao6 :
      ((∀ x ∈ oN ×ˢ Icc 0 β, 0 < x.1.1 → 0 < A (τ x)) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, x.1.1 < 0 → A (τ x) < 0)) ∨
      ((∀ x ∈ oN ×ˢ Icc 0 β, 0 < x.1.1 → A (τ x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, x.1.1 < 0 → 0 < A (τ x)))) :
    let raw : Bool → Set E := fun positive => inner ∪
      (τ ∘ bBm β side positive) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
    ∃ B : E →ᵃ[ℝ] ℝ,
      B.linear ≠ 0 ∧ (∀ x, B x = 0 ↔ A x = 0) ∧
      (∀ x ∈ raw true, 0 ≤ B x) ∧
      (∀ x ∈ raw false, B x ≤ 0) ∧
      ∀ positive x, x ∈ raw positive → B x = 0 → x ∈ inner := by
  obtain ⟨B, hB, hBA, hpos, hneg⟩ :
      ∃ B : E →ᵃ[ℝ] ℝ, B.linear ≠ 0 ∧ (∀ x, B x = 0 ↔ A x = 0) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, 0 < x.1.1 → 0 < B (τ x)) ∧
        (∀ x ∈ oN ×ˢ Icc 0 β, x.1.1 < 0 → B (τ x) < 0) := by
    rcases ao6 with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · exact ⟨A, hA, fun _ => Iff.rfl, hp, hn⟩
    · refine ⟨-A, ?_, ?_, ?_, ?_⟩
      · simpa using hA
      · intro x
        simp
      · intro x hx hs
        exact neg_pos.mpr (hp x hx hs)
      · intro x hx hs
        exact neg_neg_of_pos (hn x hx hs)
  have aQp (x : C3) (hx : x ∈ oN ×ˢ Icc 0 β) :
      B (τ x) = 0 ↔ x.1.1 = 0 := (hBA _).trans (hzero x hx)
  have qM6 (x : E) (hx : x ∈ inner) : B x = 0 := (hBA x).mpr (hinner x hx)
  refine ⟨B, hB, hBA, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact (qM6 x hx).ge
    · have hm := dHO hβ side true hp
      have hs : 0 ≤ (bBm β side true p).1.1 := by
        rw [df8]
        simp only [if_true]
        linarith [hp.2.2]
      rcases lt_or_eq_of_le hs with hs | hs
      · exact (hpos _ hm hs).le
      · exact ((aQp _ hm).mpr hs.symm).ge
  · intro x hx
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact (qM6 x hx).le
    · have hm := dHO hβ side false hp
      have hs : (bBm β side false p).1.1 ≤ 0 := by
        rw [df8]
        simp only [Bool.false_eq_true, if_false]
        linarith [hp.2.2]
      rcases lt_or_eq_of_le hs with hs | hs
      · exact (hneg _ hm hs).le
      · exact ((aQp _ hm).mpr hs).le
  · intro positive x hx hz
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact hx
    · have hm := dHO hβ side positive hp
      have hs := (aQp _ hm).mp hz
      rw [df8] at hs
      have hu : p.2 = 1 := by
        cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;>
          linarith
      apply lW
      refine ⟨β / 32 * p.1, hm.2, ?_⟩
      change τ _ = τ (bBm β side positive p)
      congr 1
      rw [df8, hu]
      cases side <;> cases positive <;> norm_num
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaqL (z : V3) (hz : ‖z‖ < 2) :
    ∃ G : V3 ≃ₜ V3, G.toOpenPartialHomeomorph ∈ jz V3 ∧
      G 0 = z ∧ EqOn G id (closedBall (0 : V3) 2)ᶜ := by
  obtain ⟨M,hM,hM0,hout⟩ := qNG z hz
  have hfix : EqOn M id (closedBall (0 : V3) 2)ᶜ := by
    intro x hx
    apply hout
    exact (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le
  have hMC : M '' closedBall (0 : V3) 2 = closedBall (0 : V3) 2 := by
    apply compl_injective
    rw [←image_compl_eq M.bijective,hfix.image_eq_self]
  let H := (M.image (closedBall (0 : V3) 2)).trans (Homeomorph.setCongr hMC)
  have hH : H.f8 := ⟨M,hM,fun _ => rfl⟩
  have auH : ∀ x : closedBall (0 : V3) 2,
      (x : V3) ∈ frontier (closedBall (0 : V3) 2) → H x = x := by
    intro x hx
    apply Subtype.ext
    apply hout
    rw [frontier_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)] at hx
    exact (mem_sphere_zero_iff_norm.mp hx).ge
  let G := H.aY7 isClosed_closedBall auH
  refine ⟨G,?_,?_,?_⟩
  · apply G.toOpenPartialHomeomorph.iMM
    intro x _
    obtain ⟨K,hK,hxK,_⟩ := SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
    exact ⟨K.space,hxK (mem_singleton x),
      hH.kcB isClosed_closedBall auH K hK⟩
  · change H.aY7 isClosed_closedBall auH 0 = z
    rw [H.bBo isClosed_closedBall auH (mem_closedBall_self (by norm_num))]
    exact hM0
  · intro x hx
    exact H.b7E isClosed_closedBall auH hx
theorem aaqM
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U,
      ∃ (F : X ≃ₜ X) (C : Set X), Qf C ∧ EqOn F id Cᶜ ∧ F p = q ∧
        (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) := by
  obtain ⟨i,hpi⟩ := hcover p
  let B := e i
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.mp B.open_target (B p) (B.map_source hpi)
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let A : V3 ≃ᴬ[ℝ] V3 :=
    (LinearEquiv.smulOfNeZero ℝ V3 r hr.ne').toContinuousLinearEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ V3 (B p))
  let Q := B.transHomeomorph A.symm.toHomeomorph
  have hA (z : V3) : A z = B p + r • z := rfl
  have hQp : Q p = 0 := by
    change A.symm (B p) = 0
    apply A.injective
    rw [A.apply_symm_apply,hA,smul_zero,add_zero]
  have hQT : closedBall (0 : V3) 2 ⊆ Q.target := by
    intro z hz
    change A z ∈ B.target
    apply hεB
    rw [mem_ball,dist_eq_norm,hA,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hz' := mem_closedBall_zero_iff.mp hz
    have hh : r * ‖z‖ ≤ r * 2 := mul_le_mul_of_nonneg_left hz' hr.le
    have cQ : r * 2 < ε := by dsimp [r]; linarith
    exact hh.trans_lt cQ
  have hQ (k : ι) : (e k).symm.trans Q ∈ jz V3 := by
    change (e k).symm.trans (B.transHomeomorph A.symm.toHomeomorph) ∈ _
    rw [←OpenPartialHomeomorph.trans_transHomeomorph,
      OpenPartialHomeomorph.transHomeomorph_eq_trans]
    apply (jz V3).trans (he k i)
    apply (amL _).mpr
    exact adV A.symm.toContinuousAffineMap isOpen_univ
  let U := Q.source ∩ Q ⁻¹' ball (0 : V3) 2
  have hU : IsOpen U := Q.isOpen_inter_preimage isOpen_ball
  refine ⟨U,hU,⟨hpi,?_⟩,?_⟩
  · rw [mem_preimage,hQp]
    exact mem_ball_self (by norm_num)
  intro q hq
  obtain ⟨G,hG,hG0,atp⟩ := aaqL (Q q)
    (mem_ball_zero_iff.mp hq.2)
  obtain ⟨F,hFQ,ayo⟩ := Q.symm.efT G
    (isCompact_closedBall _ _) hQT atp
  have yI (k l : ι) : (e k).symm.trans (F.toOpenPartialHomeomorph.trans (e l)) ∈
      jz V3 :=
    Q.symm.eZ2 (e k).symm (e l).symm
      G F (isCompact_closedBall _ _) hQT atp hFQ ayo hG (hQ k) (hQ l) (he k l)
  refine ⟨F,Q.symm '' closedBall (0 : V3) 2,
    (isCompact_closedBall _ _).image_of_continuousOn (Q.symm.continuousOn.mono hQT),
    ayo,?_,yI,?_⟩
  · have hv := hFQ (show p ∈ Q.symm.target from hpi)
    change F p = Q.symm (G (Q p)) at hv
    rw [hQp,hG0,Q.left_inv hq.1] at hv
    exact hv
  · intro k l
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using
      (jz V3).symm (yI l k)
theorem aaqN
    {X ι : Type*} [Qb X] [T2Space X] [PreconnectedSpace X]
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) (p q : X) :
    ∃ (F : X ≃ₜ X) (C : Set X), Qf C ∧ EqOn F id Cᶜ ∧ F p = q ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) := by
  let Rel (x y : X) : Prop := ∃ (F : X ≃ₜ X) (C : Set X),
    Qf C ∧ EqOn F id Cᶜ ∧ F x = y ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3)
  have adx {x y z : X} (hxy : Rel x y) (hyz : Rel y z) : Rel x z := by
    obtain ⟨F,C,hC,hfix,hxy,hF,hFi⟩ := hxy
    obtain ⟨G,D,hD,a5W,hyz,hG,hGi⟩ := hyz
    refine ⟨F.trans G,C ∪ D,hC.union hD,?_,?_,
      b3b e hcover F G hF hG,
      b3b e hcover G.symm F.symm hGi hFi⟩
    · intro w hw
      change G (F w) = w
      rw [hfix (fun h => hw (Or.inl h))]
      exact a5W (fun h => hw (Or.inr h))
    · change G (F x) = z
      rw [hxy,hyz]
  have hsymm {x y : X} (hxy : Rel x y) : Rel y x := by
    obtain ⟨F,C,hC,hfix,hxy,hF,hFi⟩ := hxy
    refine ⟨F.symm,C,hC,?_,?_,hFi,hF⟩
    · intro w hw
      apply F.injective
      change F (F.symm w) = F w
      rw [F.apply_symm_apply]
      exact (hfix hw).symm
    · rw [←hxy,F.symm_apply_apply]
  have hlocal (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Rel x y :=
    aaqM e hcover he x
  let A : Set X := {x | Rel p x}
  have hA : IsOpen A := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨U,hU,hxU,aJy⟩ := hlocal x
    exact ⟨U,fun y hy => adx hx (aJy y hy),hU,hxU⟩
  have hAc : IsOpen Aᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨U,hU,hxU,aJy⟩ := hlocal x
    exact ⟨U,fun y hy hyA => hx (adx hyA (hsymm (aJy y hy))),hU,hxU⟩
  have hpA : p ∈ A := by
    obtain ⟨U,_,hpU,aJy⟩ := hlocal p
    exact aJy p hpU
  have hAU : A = univ := (show IsClopen A from ⟨isOpen_compl_iff.mp hAc,hA⟩).eq_univ ⟨p,hpA⟩
  have hqA : q ∈ A := hAU.symm ▸ mem_univ q
  exact hqA
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aakL
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : OpenPartialHomeomorph X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (T : P3 ≃ᴬ[ℝ] V3)
    {D rim : Set (ℝ × ℝ)} (hD : c8 (ℝ × ℝ) D rim)
    (h : D ≃ₜ D) (hh : h.f8)
    (hfix : ∀ x : D, (x : ℝ × ℝ) ∈ rim → h x = x)
    {U : Set X} (hU : IsOpen U)
    (hzero : ∀ z ∈ D, T (z, 0) ∈ B.target ∧ B.symm (T (z, 0)) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ T '' (D ×ˢ Icc (-r) r) ⊆ B.target ∧
      let C := (B.symm ∘ T) '' (D ×ˢ Icc (-r) r)
      IsCompact C ∧ C ⊆ U ∧
      ∃ F : X ≃ₜ X,
        (∀ x : D, F (B.symm (T ((x : ℝ × ℝ), 0))) =
          B.symm (T ((h x : ℝ × ℝ), 0))) ∧
        (∀ y ∉ C, F y = y) ∧ (∀ y ∉ U, F y = y) ∧
        (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3 := by
  obtain ⟨r, hr, _, hT, _, _, hCU, hcompact, _, bqH, _, _⟩ :=
    B.aakM T hD hU hzero
  let S := D ×ˢ Icc (-r) r
  have hTS : T '' S ⊆ B.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hT hx
  obtain ⟨G, anu, aoQ, anQ, _⟩ :=
    aakN T hD h hh hfix hr
  have atp : EqOn G id (T '' S)ᶜ := by
    intro y hy
    exact anQ y (fun hi => hy (interior_subset hi))
  obtain ⟨F, hFB, ayo⟩ :=
    B.symm.efT G bqH.isCompact hTS atp
  have yI (i j : ι) :
      (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 :=
    B.symm.eZ2
      (e i).symm (e j).symm G F bqH.isCompact hTS atp hFB ayo anu
      (hB i) (hB j) (he i j)
  have himage : B.symm '' (T '' S) = (B.symm ∘ T) '' S := image_image _ _ _
  have dWa (y : X) (hy : y ∉ (B.symm ∘ T) '' S) : F y = y :=
    ayo (fun hm => hy (himage ▸ hm))
  refine ⟨r, hr, hTS, hcompact, hCU, F, ?_, dWa, ?_, yI, ?_⟩
  · intro x
    have hx : T ((x : ℝ × ℝ), 0) ∈ B.target := (hzero x x.property).1
    have hy : B.symm (T ((x : ℝ × ℝ), 0)) ∈ B.source := B.mapsTo_symm hx
    have hval := hFB hy
    change F (B.symm (T ((x : ℝ × ℝ), 0))) =
      B.symm (G (B (B.symm (T ((x : ℝ × ℝ), 0))))) at hval
    rw [B.right_inv hx, aoQ x] at hval
    exact hval
  · intro y hy
    exact dWa y (fun hm => hy (hCU hm))
  · intro i j
    have hinv := (jz V3).symm (yI j i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using hinv
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem aaqD
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ C : ((A 0).space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) ≃ₜ
          (K.ai9 (A 0)).space,
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      C.f8 ∧
      (∀ (x : s → ℝ × V3) (hx : x ∈ (A 0).space),
        (C ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : s → ℝ × V3) = x) ∧
      ∀ x : ((A 0).space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        (C x : s → ℝ × V3) ∈ (A 0).space ↔ (x : (s → ℝ × V3) × ℝ).2 = 0 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, _, _, _, hHB, dH2, clK, _, u6, _, agu⟩ :=
    aaKA hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  have hcard (u : Finset (s → ℝ × V3)) (hu : u ∈ (A 0).faces) : u.card ≤ 3 := by
    obtain ⟨v, _, huv, hvc⟩ := dH2 u hu
    have hle := Finset.card_le_card huv
    rwa [hvc] at hle
  obtain ⟨P⟩ := T.mED (hA 0).1 hcard (hA 0).2.2 clK u6
  obtain ⟨V⟩ := P.mEE (hA 0).1 hcard (hA 0).2.2
    (fun p => agu p p.property)
  obtain ⟨C, hC, hC0, hCb, _⟩ := V.mEF (hA 0).2.2
  exact ⟨s, F, K, A, H, g, HB, hK, hL, C, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hHB, hC, hC0, hCb⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "P2" => (ℝ×ℝ)
theorem aaJ5
    {κ : Type*} [Finite κ]
    (n:κ→ℕ) (P:∀i,Polygon P2 (n i+3))
    (hP:∀i,(P i).vH) (hPi:∀i,Function.Injective (P i))
    (hdis:Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    {U:Set P2} (adX:∃i,closure (P i).inside⊆U) :
    ∃i,closure (P i).inside⊆U ∧
      ∀j,i≠j → Disjoint (closure (P i).inside) ((P j).boundary ℝ) := by
  classical
  let Good := {i:κ // closure (P i).inside⊆U}
  have : Nonempty Good := by
    obtain ⟨i,hi⟩ := adX
    exact ⟨⟨i,hi⟩⟩
  obtain ⟨A,hA⟩ := (finite_range (fun i:Good => closure (P i).inside)).isPWO.exists_minimal
    (range_nonempty (fun i:Good => closure (P i).inside))
  obtain ⟨i,rfl⟩ := hA.1
  refine ⟨i.val,i.property,?_⟩
  intro j hij
  rcases (P i).iPa (P j)
    (hP i) (hPi i) (hP j) (hPi j) (hdis hij) with lU | abY
  · have hsub := (P i).ef8 (P j)
      (hP i) (hPi i) (hP j) (hPi j) lU
    have aaJ6 : closure (P j).inside⊆U := hsub.trans (subset_closure.trans i.property)
    have wL : closure (P i).inside⊆closure (P j).inside :=
      hA.2 (mem_range_self (⟨j,aaJ6⟩:Good)) (hsub.trans subset_closure)
    obtain ⟨x,hxb⟩ := ((P i).cvZ (hP i) (hPi i)).nonempty
    have an3 : x∈closure (P i).inside := by
      rw [←(P i).aDc (hP i) (hPi i)] at hxb
      exact frontier_subset_closure hxb
    exact ((hsub (wL an3)).1 hxb).elim
  · apply disjoint_left.mpr
    intro x hx hxj
    rw [(P i).dgE (hP i) (hPi i)] at hx
    exact hx (abY hxj)
theorem aaJ7
    {κ α : Type*} [Finite κ]
    (n:κ→ℕ) (P:∀i,Polygon P2 (n i+3))
    (hP:∀i,(P i).vH) (hPi:∀i,Function.Injective (P i))
    (hdis:Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    {U:Set P2} (adX:∃i,closure (P i).inside⊆U)
    (arcs:α→Set P2) (hconn:∀a,IsPreconnected (arcs a))
    (rP:∀a,∃x∈arcs a,x∉U)
    (aDB:∀a i,Disjoint (arcs a) ((P i).boundary ℝ)) :
    ∃i,c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside⊆U ∧
      Disjoint (⋃a,arcs a) (closure (P i).inside) ∧
      closure (P i).inside∩((⋃a,arcs a)∪(⋃j,(P j).boundary ℝ))=(P i).boundary ℝ ∧
      Disjoint (P i).inside ((⋃a,arcs a)∪(⋃j,(P j).boundary ℝ)) := by
  obtain ⟨i,hiU,hi⟩ := aaJ5 n P hP hPi hdis adX
  have afn : Disjoint (⋃a,arcs a) (closure (P i).inside) := by
    apply disjoint_iUnion_left.mpr
    intro a
    apply dO.Annuli.mKJ (P i) (hP i) (hPi i)
      (hconn a) (aDB a i)
    obtain ⟨x,hxa,hxU⟩ := rP a
    exact ⟨x,hxa,fun hx => hxU (hiU hx)⟩
  have agL : closure (P i).inside∩(⋃j,(P j).boundary ℝ)=(P i).boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx,df3⟩
      obtain ⟨j,hxj⟩ := mem_iUnion.mp df3
      by_cases hij : i=j
      · exact hij.symm ▸ hxj
      · exact (disjoint_left.mp (hi j hij) hx hxj).elim
    · intro x hx
      exact ⟨((P i).aK1 (hP i) (hPi i)).1 hx,
        mem_iUnion_of_mem i hx⟩
  have hinter : closure (P i).inside∩((⋃a,arcs a)∪(⋃j,(P j).boundary ℝ))=
      (P i).boundary ℝ := by
    rw [inter_union_distrib_left,afn.symm.inter_eq,empty_union,agL]
  refine ⟨i,(P i).aK1 (hP i) (hPi i),hiU,afn,hinter,?_⟩
  apply disjoint_left.mpr
  intro x hx df3
  exact hx.1 (hinter.subset ⟨subset_closure hx,df3⟩)
theorem qTD
    {κ:Type*} [Finite κ] (pieces:κ→Set P2)
    (hdis:Pairwise fun i j => Disjoint (pieces i) (pieces j))
    {Rim U:Set P2} (hRU:Disjoint Rim U)
    (ayf:∀i,c8 ℝ (pieces i) (pieces i∩Rim) ∨
      ∃(n:ℕ)(P:Polygon P2 (n+3)),Function.Injective P ∧ P.vH ∧
        P.boundary ℝ=pieces i ∧ Disjoint (pieces i) Rim)
    (adX:∃(i:κ)(n:ℕ)(P:Polygon P2 (n+3)),Function.Injective P ∧
      P.vH ∧ P.boundary ℝ=pieces i ∧ closure P.inside⊆U) :
    ∃(i:κ)(n:ℕ)(P:Polygon P2 (n+3)),Function.Injective P ∧
      P.vH ∧ P.boundary ℝ=pieces i ∧
      c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      closure P.inside⊆U ∧
      closure P.inside∩(⋃j,pieces j)=P.boundary ℝ ∧
      Disjoint P.inside (⋃j,pieces j) := by
  classical
  let C := {i:κ // Disjoint (pieces i) Rim}
  let A := {i:κ // ¬Disjoint (pieces i) Rim}
  have a8Y (i:C) : ∃(n:ℕ)(P:Polygon P2 (n+3)),Function.Injective P ∧
      P.vH ∧ P.boundary ℝ=pieces i := by
    rcases ayf i with ha | ⟨n,P,hPi,hP,hPb,_⟩
    · obtain ⟨u,v,_,huv⟩ := ha.brT
      have hu := huv.symm.subset (show u∈({u,v}:Set P2) from Or.inl rfl)
      exact (disjoint_left.mp i.property hu.1 hu.2).elim
    · exact ⟨n,P,hPi,hP,hPb⟩
  choose n P hPi hP hPb using a8Y
  have aLv:Pairwise fun i j:C => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ) := by
    intro i j hij
    rw [hPb i,hPb j]
    exact hdis (fun h => hij (Subtype.ext h))
  have kZs:∃i:C,closure (P i).inside⊆U := by
    obtain ⟨i,m,Q,hQi,hQ,hQb,hQU⟩ := adX
    have hi:Disjoint (pieces i) Rim := by
      apply disjoint_left.mpr
      intro x hxi hxr
      exact disjoint_left.mp hRU hxr
        (hQU ((Q.aK1 hQ hQi).1 (hQb.symm.subset hxi)))
    refine ⟨⟨i,hi⟩,?_⟩
    have lU:(P ⟨i,hi⟩).inside=Q.inside := by
      unfold Polygon.inside
      rw [hPb,hQb]
    simpa only [lU] using hQU
  have awT (i:A) : c8 ℝ (pieces i) (pieces i∩Rim) := by
    rcases ayf i with ha | ⟨_,_,_,_,_,hc⟩
    · exact ha
    · exact (i.property hc).elim
  have rP (i:A) : ∃x∈pieces i,x∉U := by
    obtain ⟨u,v,_,huv⟩ := (awT i).brT
    have hu := huv.symm.subset (show u∈({u,v}:Set P2) from Or.inl rfl)
    exact ⟨u,hu.1,fun hxU => disjoint_left.mp hRU hu.2 hxU⟩
  have hsep (i:A)(j:C):Disjoint (pieces i) ((P j).boundary ℝ) := by
    rw [hPb]
    exact hdis (fun h => i.property (h.symm ▸ j.property))
  obtain ⟨i,hball,hiU,_,hinter,kO⟩ := aaJ7
    n P hP hPi aLv kZs (fun i:A => pieces i)
    (fun i => (awT i).isConnected.2) rP hsep
  have hunion:(⋃i:A,pieces i)∪(⋃i:C,(P i).boundary ℝ)=⋃i,pieces i := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem i.val hi
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem i.val ((hPb i).subset hi)
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hc:Disjoint (pieces i) Rim
      · exact Or.inr (mem_iUnion_of_mem (⟨i,hc⟩:C) ((hPb ⟨i,hc⟩).symm.subset hi))
      · exact Or.inl (mem_iUnion_of_mem (⟨i,hc⟩:A) hi)
  exact ⟨i,n i,P i,hPi i,hP i,hPb i,hball,hiU,hunion ▸ hinter,hunion ▸ kO⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem qRI
    {X Y : Type*} [Qb X] [Qb Y]
    {s u : Set X} {t v : Set Y} (hs : IsClosed s) (hu : IsClosed u)
    (e : C(s,t)) (f : C(u,v))
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x,hxs⟩ : Y) = f ⟨x,hxu⟩) :
    ∃ F : C((s ∪ u : Set X), (t ∪ v : Set Y)),
      (∀ x : s, (F ⟨x,Or.inl x.property⟩ : Y) = e x) ∧
      (∀ x : u, (F ⟨x,Or.inr x.property⟩ : Y) = f x) := by
  classical
  let F : (s ∪ u : Set X) → (t ∪ v : Set Y) := fun x =>
    if hx : (x : X) ∈ s then ⟨e ⟨x,hx⟩,Or.inl (e ⟨x,hx⟩).property⟩
    else ⟨f ⟨x,x.property.resolve_left hx⟩,Or.inr (f ⟨x,x.property.resolve_left hx⟩).property⟩
  have hFs (x : s) : F ⟨x,Or.inl x.property⟩ = ⟨e x,Or.inl (e x).property⟩ := by
    simp only [F,dif_pos x.property]
  have hFu (x : u) : F ⟨x,Or.inr x.property⟩ = ⟨f x,Or.inr (f x).property⟩ := by
    by_cases hx : (x : X) ∈ s
    · apply Subtype.ext
      simpa only [F,dif_pos hx] using hagree x hx x.property
    · simp only [F,dif_neg hx]
  let S : Set (s ∪ u : Set X) := {x | (x : X) ∈ s}
  let U : Set (s ∪ u : Set X) := {x | (x : X) ∈ u}
  have hcS : Qg F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qe (fun x : S =>
        (⟨e ⟨x.val.val,x.property⟩,Or.inl (e ⟨x.val.val,x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFs ⟨x.val.val,x.property⟩
  have hcU : Qg F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qe (fun x : U =>
        (⟨f ⟨x.val.val,x.property⟩,Or.inr (f ⟨x.val.val,x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFu ⟨x.val.val,x.property⟩
  have hcover : S ∪ U = univ := eq_univ_of_forall fun x => x.property
  have hcont := hcS.union_of_isClosed hcU
    (hs.preimage continuous_subtype_val) (hu.preimage continuous_subtype_val)
  rw [hcover] at hcont
  exact ⟨⟨F,continuousOn_univ.mp hcont⟩,
    fun x => congrArg Subtype.val (hFs x),fun x => congrArg Subtype.val (hFu x)⟩
theorem aaCB
    {X Y : Type*} [Qb X] [Qb Y]
    {s u : Set X} {t v : Set Y}
    (hs : IsClosed s) (hu : IsClosed u) (ht : IsClosed t) (hv : IsClosed v)
    (e : s ≃ₜ t) (f : u ≃ₜ v)
    (adq : ∀ x : s, (x : X) ∈ u ↔ (e x : Y) ∈ v)
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x,hxs⟩ : Y) = f ⟨x,hxu⟩) :
    ∃ H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set Y),
      (∀ x : s, (H ⟨x,Or.inl x.property⟩ : Y) = e x) ∧
      (∀ x : u, (H ⟨x,Or.inr x.property⟩ : Y) = f x) := by
  obtain ⟨F,hFs,hFu⟩ := qRI hs hu
    ⟨e,e.continuous⟩ ⟨f,f.continuous⟩ hagree
  have mIG (y : Y) (hyt : y ∈ t) (hyv : y ∈ v) :
      (e.symm ⟨y,hyt⟩ : X) = f.symm ⟨y,hyv⟩ := by
    have hxu : (e.symm ⟨y,hyt⟩ : X) ∈ u :=
      (adq _).mpr (by simpa only [e.apply_symm_apply] using hyv)
    have heq : f ⟨e.symm ⟨y,hyt⟩,hxu⟩ = ⟨y,hyv⟩ := by
      apply Subtype.ext
      rw [← hagree _ (e.symm ⟨y,hyt⟩).property hxu]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hyt⟩)
    exact congrArg Subtype.val (f.injective (heq.trans (f.apply_symm_apply _).symm))
  obtain ⟨G,hGt,hGv⟩ := qRI ht hv
    ⟨e.symm,e.symm.continuous⟩ ⟨f.symm,f.symm.continuous⟩ mIG
  have hGF : Function.LeftInverse G F := by
    intro x
    apply Subtype.ext
    rcases x.property with hx | hx
    · have hFx : F x = ⟨e ⟨x,hx⟩,Or.inl (e ⟨x,hx⟩).property⟩ :=
        Subtype.ext (hFs ⟨x,hx⟩)
      rw [hFx,hGt]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
    · have hFx : F x = ⟨f ⟨x,hx⟩,Or.inr (f ⟨x,hx⟩).property⟩ :=
        Subtype.ext (hFu ⟨x,hx⟩)
      rw [hFx,hGv]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x,hx⟩)
  have hFG : Function.RightInverse G F := by
    intro y
    apply Subtype.ext
    rcases y.property with hy | hy
    · have hGy : G y = ⟨e.symm ⟨y,hy⟩,Or.inl (e.symm ⟨y,hy⟩).property⟩ :=
        Subtype.ext (hGt ⟨y,hy⟩)
      rw [hGy,hFs]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
    · have hGy : G y = ⟨f.symm ⟨y,hy⟩,Or.inr (f.symm ⟨y,hy⟩).property⟩ :=
        Subtype.ext (hGv ⟨y,hy⟩)
      rw [hGy,hFu]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y,hy⟩)
  exact ⟨{
    toFun := F
    invFun := G
    left_inv := hGF
    right_inv := hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous },hFs,hFu⟩
local notation "V3" => (Fin 3 → ℝ)
end PoincareMT.aY
end
section
set_option maxHeartbeats 1000000
open Set Metric Geometry SignType
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarA
    {X G ι : Type*} [Qb X]
    [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (F : X → G)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target) :
    ∃ P : SimplicialComplex ℝ G, P.faces.Finite ∧ P.space = F '' S := by
  have hmap : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      rw [s.map_eq z, hz]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let J := K.aVZ (closedBall (0 : V3) 1)
  have hJ : J.faces.Finite := K.a8i _ hK
  have hJs : J.space = sphere (0 : V3) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  have hsJ : e5 e s.map J.space := hJs.symm ▸ s.afd
  obtain ⟨P, hP, hPs⟩ :=
    (hsJ.aQN J hJ hF).a9z
  exact ⟨P, hP, by rw [hPs, hJs, image_comp, hmap]⟩
theorem oG.aarB
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S : Set X}
    (s : oG e S) (hR : Qf R) (he : j3 e R)
    (hSR : S ⊆ interior R) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L N : SimplicialComplex ℝ (t → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (t → ℝ × V3) → R)
      (W Rpos aZd : Set X)
      (B : N.vertices → Qa X V3),
      Qe F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ L ≤ K ∧ N ≤ K ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧ N.space = F '' S ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      Qg g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      IsOpen W ∧ S ⊆ W ∧ Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' Rpos) ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' aZd) ∧
      (∀ p : N.vertices,
        MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
        (B p).source ⊆ W ∧
        (∀ i, (e i).symm.trans (B p) ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B p (g z)) ∧
        InjOn (fun z => B p (g z)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (B p).source ∧
          O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
        B p (g p) ∈ interior ((fun z => B p (g z)) '' (K.jZ p).space) ∧
        ∀ z ∈ (K.jZ p).space,
          (z ∈ N.space ↔ (B p (g z)) 0 = 0) ∧
          ((g z : X) ∈ Rpos ↔ 0 ≤ (B p (g z)) 0) ∧
          ((g z : X) ∈ aZd ↔ (B p (g z)) 0 ≤ 0)) ∧
      ∀ p q : N.vertices, EqOn
        (fun z => sign ((B p (g z)) 0)) (fun z => sign ((B q (g z)) 0))
        ((K.jZ p).space ∩ (K.jZ q).space) := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨t, F, K0, L0, H0, hFc, hF, hK0, gRa, hL0, aGr, e0r,
    hH0, _, r8⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hR he.halfspace
  obtain ⟨N0, hN0, iy0⟩ := s.aarA F hF
  have mEA : N0.space ⊆ K0.space := by
    rw [iy0, aGr]
    exact image_mono (hSR.trans interior_subset)
  obtain ⟨x0, hx0⟩ :=
    (show (sphere (0 : V3) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  let r0 : R := ⟨s.parametrization ⟨x0, hx0⟩,
    interior_subset (hSR (s.parametrization ⟨x0, hx0⟩).property)⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K0 hK0 H0 F subset_rfl r0 hH0 r8
  have awv : InjOn F R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H0.injective (Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))))
  have hFg (z : t → ℝ × V3) (hz : z ∈ K0.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hH0 (H0.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))
  have hgS (z : t → ℝ × V3) (hz : z ∈ K0.space) :
      (g z : X) ∈ S ↔ z ∈ N0.space := by
    rw [iy0]
    constructor
    · intro h
      exact ⟨g z, h, hFg z hz⟩
    · rintro ⟨y, hy, hyz⟩
      have hyR := interior_subset (hSR hy)
      exact awv hyR (g z).property (hyz.trans (hFg z hz).symm) ▸ hy
  obtain ⟨W, Rp, Rn, hW, hSW, hu, hi, hpc, hnc, hlocal⟩ :=
    s.aaru he.compatible (fun x _ => he.cover x)
  choose C hxC hCW hC kH using fun x : S => hlocal x x.property
  let xS : N0.space → S := fun z => ⟨g z, (hgS z (mEA z.property)).mpr z.property⟩
  let J : Fin 2 → SimplicialComplex ℝ (t → ℝ × V3) := ![L0, N0]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i <;> assumption
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    fin_cases i
    · exact SimplicialComplex.zV gRa
    · exact mEA
  obtain ⟨K, A, hK, asp, hA, ac6⟩ :=
    abw.mEB K0 hK0
      (N0.adC hN0) mEA (fun z => C (xS z))
      (fun z i => (hC (xS z) i).1) (fun z => hxC (xS z))
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _) J hJ hJK
  let H : R ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hg' (z : K.space) : (g z : X) = (H.symm z : X) :=
    hg ⟨z, asp.aaN.subset z.property⟩
  have hNs : (A 1).space = N0.space := (hA 1).2.1
  have ao3 (p : (A 1).vertices) : ∃ z : N0.space,
      MapsTo (fun w => (g w : X)) (K.jZ p).space (C (xS z)).source ∧
      (K.jZ p).n9 (fun w => C (xS z) (g w)) := by
    obtain ⟨z, _, hsource, n8⟩ := ac6 p ((hA 1).1 p.property)
      (hNs.subset ((A 1).vertices_subset_space p.property))
    exact ⟨z, hsource, n8⟩
  choose z hsource n8 using ao3
  let B (p : (A 1).vertices) := C (xS (z p))
  have oq (p : (A 1).vertices) (w : t → ℝ × V3)
      (hw : w ∈ (K.jZ p).space) :
      (w ∈ (A 1).space ↔ (B p (g w)) 0 = 0) ∧
      ((g w : X) ∈ Rp ↔ 0 ≤ (B p (g w)) 0) ∧
      ((g w : X) ∈ Rn ↔ (B p (g w)) 0 ≤ 0) := by
    have cB1 : K.jZ (p : t → ℝ × V3) ≤ K := fun _ ht => ht.1
    have hwK : w ∈ K0.space := asp.aaN.subset
      (SimplicialComplex.zV cB1 hw)
    have hm := kH (xS (z p)) (g w) (hsource p hw)
    exact ⟨((Set.ext_iff.mp hNs w).trans (hgS w hwK).symm).trans hm.1, hm.2⟩
  refine ⟨t, F, K, A 0, A 1, H, g, W, Rp, Rn, B, hFc, hF, hK,
    (hA 0).1, (hA 1).1, (hA 0).2.2, (hA 1).2.2,
    asp.aaN.trans aGr, (hA 0).2.1.trans e0r, hNs.trans iy0,
    hH0, asp.aaN.symm ▸ hgc, hg', asp.aaN.symm ▸ abw,
    hW, hSW, hu, hi, hpc, hnc, ?_, ?_⟩
  · intro p
    have hpK : (p : t → ℝ × V3) ∈ K.vertices := (hA 1).1 p.property
    have hpS : (g p : X) ∈ S :=
      (hgS p (asp.aaN.subset (K.vertices_subset_space hpK))).mpr
        (hNs.subset ((A 1).vertices_subset_space p.property))
    obtain ⟨hinj, hO, hint⟩ :=
      K.dgd hK H g hg'
        hpK (hSR hpS) (B p) (hsource p)
    exact ⟨hsource p, hCW (xS (z p)), hC (xS (z p)), n8 p,
      hinj, hO, hint, oq p⟩
  · intro p q w hw
    change sign ((B p (g w)) 0) = sign ((B q (g w)) 0)
    have hp := oq p w hw.1
    have hq := oq q w hw.2
    have hn : (B p (g w)) 0 ≤ 0 ↔ (B q (g w)) 0 ≤ 0 := hp.2.2.symm.trans hq.2.2
    have hz : (B p (g w)) 0 = 0 ↔ (B q (g w)) 0 = 0 := hp.1.symm.trans hq.1
    rcases lt_trichotomy ((B p (g w)) 0) 0 with hlt | heq | hgt
    · rw [sign_eq_neg_one_iff.mpr hlt,
        sign_eq_neg_one_iff.mpr (lt_of_le_of_ne (hn.mp hlt.le)
          (fun h => (ne_of_lt hlt) (hz.mpr h)))]
    · rw [sign_eq_zero_iff.mpr heq, sign_eq_zero_iff.mpr (hz.mp heq)]
    · rw [sign_eq_one_iff.mpr hgt, sign_eq_one_iff.mpr
        (lt_of_not_ge (fun h => (not_le_of_gt hgt) (hn.mpr h))) ]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem oG.qOF
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLP : L.boundary ℝ ⊆ P.space)
    (B : Qa V3 P3) {w : V3}
    (hw : w ∈ B.source) (hBw : B w = 0)
    (hBS : ∀ x ∈ B.source, x ∈ P.space ↔ (B x).2 = 0)
    (hBL : ∀ x ∈ L.boundary ℝ ∩ B.source, (B x).1.1 = 0) :
    ∃ (g : V3 → V3) (m : ℕ) (R : Polygon V3 (m + 3)) (d₀ d₁ : Set V3),
      fF g P.space ∧ InjOn g P.space ∧
      MapsTo g P.space (sphere (0 : V3) 1) ∧
      Function.Injective R ∧ R.vH ∧
      R.boundary ℝ = g '' L.boundary ℝ ∧
      c8 (ℝ × ℝ) d₀ (R.boundary ℝ) ∧
      c8 (ℝ × ℝ) d₁ (R.boundary ℝ) ∧
      d₀ ∪ d₁ = sphere (0 : V3) 1 ∧ d₀ ∩ d₁ = R.boundary ℝ ∧
      e5 e s.map d₀ ∧ e5 e s.map d₁ ∧
      InjOn s.map (sphere (0 : V3) 1) ∧
      (s.map '' d₀) ∪ (s.map '' d₁) = S ∧
      (s.map '' d₀) ∩ (s.map '' d₁) = Q.symm '' L.boundary ℝ ∧
      (∀ x ∈ L.boundary ℝ, s.map (g x) = Q.symm x) := by
  classical
  obtain ⟨g, hg, hgS, hgi, hright, _, _⟩ :=
    s.kcy Q hQ J P hJ hJQ hP hPs
  obtain ⟨m, R, hRi, hR, hRb⟩ :=
    L.brO hL hLi hg hLP (hgi.mono hLP)
  have hzero : (0 : P3) ∈ B.target := hBw ▸ B.map_source hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp B.open_target 0 hzero
  let z : P3 := ((ε / 2, 0), 0)
  have hz : z ∈ B.target := by
    apply hball
    change dist z 0 < ε
    simpa [z, dist_eq_norm, Prod.norm_def, abs_of_pos hε] using
      (show ε / 2 < ε ∧ 0 < ε from ⟨half_lt_self hε, hε⟩)
  have hxB : B.symm z ∈ B.source := B.map_target hz
  have hxP : B.symm z ∈ P.space := (hBS _ hxB).mpr (by rw [B.right_inv hz])
  have hxL : B.symm z ∉ L.boundary ℝ := by
    intro hx
    have hh := hBL _ ⟨hx, hxB⟩
    rw [B.right_inv hz] at hh
    exact (half_pos hε).ne' hh
  have hgr : g (B.symm z) ∉ R.boundary ℝ := by
    rw [hRb]
    rintro ⟨y, hy, heq⟩
    exact hxL ((hgi (hLP hy) hxP heq) ▸ hy)
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have aaW : sphere (0 : V3) 1 = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  have hRS : R.boundary ℝ ⊆ sphere (0 : V3) 1 := by
    rw [hRb]
    rintro _ ⟨x, hx, rfl⟩
    exact hgS (hLP hx)
  obtain ⟨d₀, d₁, hd₀, hd₁, hunion, hinter, _⟩ :=
    K.gRk hK (isCompact_closedBall (0 : V3) 1)
      (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKs.trans aaW) (by simp) R hR hRi (hRS.trans aaW.subset)
      ⟨g (B.symm z), aaW.subset (hgS hxP)⟩ hgr
  rw [← aaW] at hunion
  have fsU : d₀ ⊆ sphere (0 : V3) 1 := subset_union_left.trans hunion.subset
  have egj : d₁ ⊆ sphere (0 : V3) 1 := subset_union_right.trans hunion.subset
  have aar : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨y, hy⟩ := s.parametrization.surjective ⟨x, hx⟩
      exact ⟨y, y.property, (s.map_eq y).trans (congrArg Subtype.val hy)⟩
  have hsi : InjOn s.map (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have aato : s.map '' R.boundary ℝ = Q.symm '' L.boundary ℝ := by
    rw [hRb, image_image]
    exact image_congr (fun x hx => hright x (hLP hx))
  have hPL {d : Set V3} (hd : c8 (ℝ × ℝ) d (R.boundary ℝ))
      (hdS : d ⊆ sphere (0 : V3) 1) : e5 e s.map d := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := hd
    rw [← hDs]
    exact s.afd.restrict_finite D hD (hDs.subset.trans hdS)
  refine ⟨g, m, R, d₀, d₁, hg, hgi, hgS, hRi, hR, hRb, hd₀, hd₁,
    hunion, hinter, hPL hd₀ fsU, hPL hd₁ egj, hsi, ?_, ?_,
    fun x hx => hright x (hLP hx)⟩
  · rw [← image_union, hunion, aar]
  · rw [← hsi.image_inter fsU egj, hinter, aato]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) (1/8)
local notation "J" => Icc (-(1/32 : ℝ)) (1/32)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7/8) 1
local notation "D" => (norm : V3 → ℝ) ⁻¹' Icc (29/32) (31/32)
theorem aar7
    (Q : (Sphere ×ˢ I : Set (V3 × ℝ)) ≃ₜ T) (hQ : Q.f8)
    (clL : ∀ z : (Sphere ×ˢ I : Set (V3 × ℝ)),
      ‖(Q z : V3)‖ = 1-(z : V3 × ℝ).2) :
    ∃ (P : (Sphere ×ˢ J : Set (V3 × ℝ)) ≃ₜ D) (H : D ≃ₜ D),
      P.f8 ∧ H.f8 ∧ D ⊆ interior T ∧
      (∀ x : D, (x : V3) ∈ frontier D → H x = x) ∧
      (∀ z : (Sphere ×ˢ J : Set (V3 × ℝ)),
        (P z : V3) = Q ⟨((z : V3 × ℝ).1,(z : V3 × ℝ).2+1/16),
          z.property.1,by constructor <;> linarith [z.property.2.1,z.property.2.2]⟩) ∧
      (∀ z : (Sphere ×ˢ J : Set (V3 × ℝ)),
        (P.symm (H (P z)) : V3 × ℝ).1 = (z : V3 × ℝ).1 ∧
        (P.symm (H (P z)) : V3 × ℝ).2 =
          if (z : V3 × ℝ).2 ≤ 0 then (3*(z : V3 × ℝ).2+1/32)/2
          else ((z : V3 × ℝ).2+1/32)/2) := by
  let J' := Icc (1/32 : ℝ) (3/32)
  let A : J ≃ₜ J' := {
    toFun := fun t => ⟨(t : ℝ)+1/16,by constructor <;> linarith [t.property.1,t.property.2]⟩
    invFun := fun t => ⟨(t : ℝ)-1/16,by constructor <;> linarith [t.property.1,t.property.2]⟩
    left_inv := by intro t; apply Subtype.ext; dsimp; ring
    right_inv := by intro t; apply Subtype.ext; dsimp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ :=
    aa2 (show -(1/32 : ℝ) < 1/32 by norm_num)
  let a : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (1/16)
  have hA : A.f8 :=
    ⟨a,⟨L,hL,hLs,L.wY a⟩,fun _ => rfl⟩
  obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 3)
  have hid : (Homeomorph.refl Sphere).f8 :=
    ⟨id,⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ V3)⟩,fun _ => rfl⟩
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L',hL',mGD,_⟩,_⟩,_⟩ :=
    aa2 (show (1/32 : ℝ) < 3/32 by norm_num)
  obtain ⟨M,hM,hMs,_⟩ := K.bwJ L' hK hL'
  have hMs' : M.space = Sphere ×ˢ J' := by simpa only [hKs,mGD,J'] using hMs
  have hsub : Sphere ×ˢ J' ⊆ Sphere ×ˢ I :=
    fun _ hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  have hDT : D ⊆ T := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hmem (z : (Sphere ×ˢ I : Set (V3 × ℝ))) :
      (z : V3 × ℝ) ∈ Sphere ×ˢ J' ↔ (Q z : V3) ∈ D := by
    change ((z : V3 × ℝ).1 ∈ Sphere ∧ (z : V3 × ℝ).2 ∈ J') ↔
      29/32 ≤ ‖(Q z : V3)‖ ∧ ‖(Q z : V3)‖ ≤ 31/32
    rw [clL]
    constructor
    · rintro ⟨_,hz⟩
      constructor <;> linarith [hz.1,hz.2]
    · intro hz
      refine ⟨z.property.1,?_,?_⟩ <;> linarith [hz.1,hz.2]
  let Q' := Q.aqz hsub hDT hmem
  have hQ' : Q'.f8 := hQ.aqz hsub hDT hmem M hM hMs'
  let P := ((Homeomorph.Set.prod Sphere J).trans
    (((Homeomorph.refl Sphere).prodCongr A).trans (Homeomorph.Set.prod Sphere J').symm)).trans Q'
  have hP : P.f8 := (hid.prod hA).trans hQ'
  have dkb (z : (Sphere ×ˢ J : Set (V3 × ℝ))) :
      (P z : V3) = Q ⟨((z : V3 × ℝ).1,(z : V3 × ℝ).2+1/16),
        z.property.1,by constructor <;> linarith [z.property.2.1,z.property.2.2]⟩ := rfl
  have d7A (z : (Sphere ×ˢ J : Set (V3 × ℝ))) :
      ‖(P z : V3)‖ = 15/16-(z : V3 × ℝ).2 := by rw [dkb,clL]; ring
  have dWw : IsClosed D := isClosed_Icc.preimage continuous_norm
  have cW (x : D) (hx : (x : V3) ∈ frontier D) :
      (P.symm x : V3 × ℝ).2 = -(1/32) ∨ (P.symm x : V3 × ℝ).2 = 1/32 := by
    have hn := d7A (P.symm x)
    rw [P.apply_symm_apply] at hn
    have hnorm : ‖(x : V3)‖ = 29/32 ∨ ‖(x : V3)‖ = 31/32 := by
      by_contra h
      push Not at h
      have aJB : (x : V3) ∈ (norm : V3 → ℝ) ⁻¹' Ioo (29/32) (31/32) :=
        ⟨lt_of_le_of_ne x.property.1 (Ne.symm h.1),lt_of_le_of_ne x.property.2 h.2⟩
      exact hx.2 (((isOpen_Ioo.preimage continuous_norm).subset_interior_iff.mpr
        (show (norm : V3 → ℝ) ⁻¹' Ioo (29/32) (31/32) ⊆ D from
          fun _ hz => ⟨hz.1.le,hz.2.le⟩)) aJB)
    rcases hnorm with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  let P' := (Homeomorph.setCongr (congrArg (fun A : Set V3 => A ×ˢ J) hKs)).trans P
  have hP' : P'.f8 := hP.setCongr (congrArg (fun A : Set V3 => A ×ˢ J) hKs).symm rfl
  obtain ⟨H,hH,hfix,aJy,_⟩ := aavQ K hK
    (by norm_num : (0 : ℝ) < 1/32) P' hP' cW
  refine ⟨P,H,hP,hH,?_,hfix,dkb,?_⟩
  · intro x hx
    apply (isOpen_Ioo.preimage continuous_norm).subset_interior_iff.mpr
      (show (norm : V3 → ℝ) ⁻¹' Ioo (7/8) 1 ⊆ T from fun _ hz => ⟨hz.1.le,hz.2.le⟩)
    constructor <;> linarith [hx.1,hx.2]
  · intro z
    exact aJy ⟨z,hKs.symm.subset z.property.1,z.property.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aar8
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {C D : Set V3} {f : V3 → X}
    (hC : Qf C) (hf : e5 e f C) (hfi : InjOn f C)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (H : D ≃ₜ D) (hH : H.f8) (hDC : D ⊆ interior C)
    (hfix : ∀ x : D, (x : V3) ∈ frontier D → H x = x) :
    ∃ F : X ≃ₜ X,
      (∀ x : D, F (f x) = f (H x)) ∧
      EqOn F id (f '' D)ᶜ ∧
      F '' (f '' D) = f '' D ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
  obtain ⟨Q,hQS,hQT,hQf,bs3,kdm⟩ :=
    aavR hC hf hfi he
  have hD : Qf D := by
    obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := hH
    exact hKs ▸ K.adC hK
  let G := H.aY7 hD.isClosed hfix
  have atp : EqOn G id Dᶜ := fun x hx => H.b7E hD.isClosed hfix hx
  have anu : G.toOpenPartialHomeomorph ∈ jz V3 := by
    apply G.toOpenPartialHomeomorph.iMM
    intro x _
    obtain ⟨K,hK,hxK,_⟩ := SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
    exact ⟨K.space,hxK (mem_singleton x),hH.kcB hD.isClosed hfix K hK⟩
  have hDQ : D ⊆ Q.symm.source := hQT.symm.subset.trans' hDC
  obtain ⟨F,hFQ,ayo⟩ := Q.symm.efT G hD hDQ atp
  have yI (i j : ι) :
      (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈ jz V3 :=
    Q.symm.eZ2
      (e i).symm (e j).symm G F hD hDQ atp hFQ ayo anu
      (kdm i) (kdm j) (he i j)
  have hvalue (x : D) : F (f x) = f (H x) := by
    have hxQ : (x : V3) ∈ Q.target := hDQ x.property
    have hfQ : f x ∈ Q.source := by rw [←hQf]; exact Q.map_target hxQ
    have hval := hFQ hfQ
    change F (f x) = Q.symm (G (Q (f x))) at hval
    rw [bs3 _ (interior_subset (hDC x.property)),
      H.bBo hD.isClosed hfix x.property,hQf] at hval
    exact hval
  have hout : EqOn F id (f '' D)ᶜ := by
    have aap : Q.symm '' D = f '' D := by
      congr 1
      funext x
      exact hQf x
    exact aap ▸ ayo
  refine ⟨F,hvalue,hout,?_,yI,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [hvalue ⟨x,hx⟩]
      exact mem_image_of_mem f (H ⟨x,hx⟩).property
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨f (H.symm ⟨x,hx⟩),mem_image_of_mem f (H.symm ⟨x,hx⟩).property,?_⟩
      rw [hvalue,H.apply_symm_apply]
  · intro i j
    have hinv := (jz V3).symm (yI j i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using hinv
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aaQ1
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space)
    (hgi : InjOn g K.space) (hS : S ⊆ g '' K.space) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧
      M.space = K.space ∩ g ⁻¹' S := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  let H := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    H.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  have hsS (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  let q : V3 → E := fun x =>
    if hx : x ∈ Sphere then pr.symm ⟨s.map x,hS (hsS x hx)⟩ else 0
  have abR (x : Sphere) :
      q x = (pr.symm ⟨s.map x,hS (hsS x x.property)⟩ : E) := by
    simp only [q,dif_pos x.property]
  have hqK : MapsTo q Sphere K.space := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (pr.symm ⟨s.map x,hS (hsS x hx)⟩).property
  have hvalue (x : V3) (hx : x ∈ Sphere) : g (q x) = s.map x := by
    rw [abR ⟨x,hx⟩]
    exact congrArg Subtype.val (pr.apply_symm_apply ⟨s.map x,hS (hsS x hx)⟩)
  have aVd : Qg q Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (pr.symm.continuous.comp
      (s.afd.continuousOn.domRestrict.subtype_mk
        (fun x => hS (hsS x x.property))))
    convert h using 1
    funext x
    exact abR x
  obtain ⟨A,hA,hAS⟩ := a2d (ι := Fin 3)
  have hq : fF q Sphere := by
    rw [←hAS]
    exact hg.a4T he hgi A hA
      (aVd.mono hAS.subset) (fun _ hx => hqK (hAS.subset hx))
      ((s.afd.restrict_finite A hA hAS.subset).congr
        (fun x hx => (hvalue x (hAS.subset hx)).symm))
  obtain ⟨M,hM,hMs⟩ := hq.a9z
  refine ⟨M,hM,hMs.trans ?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hqK hy,by change g (q y) ∈ S; rw [hvalue y hy]; exact hsS y hy⟩
  · rintro ⟨hx,hgx⟩
    let y := s.parametrization.symm ⟨g x,hgx⟩
    have hy : s.map y = g x := by
      rw [s.map_eq y]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨g x,hgx⟩)
    exact ⟨y,y.property,hgi (hqK y.property) hx ((hvalue y y.property).trans hy)⟩
theorem aaQ2
    {X E ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space)
    (hgi : InjOn g K.space) {S : κ → Set X}
    (s : ∀ i, oG e (S i)) (hS : ∀ i, S i ⊆ g '' K.space) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧
      M.space = K.space ∩ g ⁻¹' (⋃ i, S i) := by
  classical
  choose C hC hCs using fun i =>
    (s i).aaQ1 he K hK hg hgi (hS i)
  obtain ⟨M,hM,hMs,_⟩ := SimplicialComplex.bcW C hC
  refine ⟨M,hM,hMs.trans ?_⟩
  simp only [hCs, preimage_iUnion, inter_iUnion]
theorem aaQ3
    {X E ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space)
    (hgi : InjOn g K.space) {S : κ → Set X}
    (s : ∀ i, oG e (S i)) (hS : ∀ i, S i ⊆ g '' K.space)
    {t : Finset E} (ht : t ∈ K.faces) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧
      M.space = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) := by
  classical
  obtain ⟨C,hC,hCs⟩ := aaQ2 he K hK hg hgi s hS
  obtain ⟨T,hT,hTs,_⟩ := SimplicialComplex.dtt
    (fun _ : Unit => t) (fun _ => K.indep ht)
  have czz : T.space = convexHull ℝ (t : Set E) := by
    rw [hTs]
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec, fun hx => mem_iUnion.mpr ⟨(),hx⟩⟩
  obtain ⟨M,hM,hMs⟩ := T.a2f C hT hC
  refine ⟨M,hM,hMs.trans ?_⟩
  rw [czz,hCs,←inter_assoc,inter_eq_left.mpr (K.convexHull_subset_space ht)]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaWb
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X} {T : Set E}
    (s : oG e S) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) (hT : IsConnected T)
    (π : T → S) (hπ : IsCoveringMap π)
    (p : E → E) (hp : fF p T)
    (anH : ∀ x : T, p x = F (π x)) :
    ∃ P : T ≃ₜ S, (∀ x, P x = π x) ∧
      ∃ H : sphere (0 : V3) 1 ≃ₜ T, H.f8 ∧ H.symm.f8 ∧
        ∀ z, π (H z) = s.parametrization z := by
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT
  let : CompactSpace T := isCompact_iff_compactSpace.mp hp.isCompact
  let : SimplyConnectedSpace S := s.dHU.1
  let : LocallyPathConnectedSpace S := s.dHU.2
  have hbij := Poincare.Topology.d2q hπ
  let P : T ≃ₜ S := (Equiv.ofBijective π hbij).toHomeomorphOfContinuousClosed
    hπ.continuous hπ.continuous.isClosedMap
  have hinj : InjOn p T := by
    intro x hx y hy he
    apply congrArg Subtype.val (hbij.1 (show π ⟨x,hx⟩ = π ⟨y,hy⟩ from ?_))
    apply Subtype.ext
    apply hFi (π ⟨x,hx⟩).property (π ⟨y,hy⟩).property
    exact (anH ⟨x,hx⟩).symm.trans (he.trans (anH ⟨y,hy⟩))
  obtain ⟨q0,hq0,aaWc⟩ := hp.akI hinj
  have himage : p '' T = F '' S := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨π ⟨x,hx⟩,(π ⟨x,hx⟩).property,(anH ⟨x,hx⟩).symm⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx⟩ := hbij.2 ⟨y,hy⟩
      exact ⟨x,x.property,(anH x).trans (congrArg (fun z : S => F z) hx)⟩
  let q := q0.trans (Homeomorph.setCongr himage)
  have hq : q.f8 := hq0.setCongr rfl himage
  have abR (x : T) : (q x : E) = p x := aaWc x
  obtain ⟨b,hb,atC⟩ := s.iOB F hF hFi (N := F '' S) rfl
  let H := b.trans q.symm
  have hH : H.f8 := hb.trans hq.symm
  refine ⟨P,fun _ => rfl,H,hH,hH.symm,?_⟩
  intro z
  apply Subtype.ext
  apply hFi (π (H z)).property (s.parametrization z).property
  calc
    F (π (H z)) = (q (H z) : E) := (abR (H z)).trans (anH (H z)) |>.symm
    _ = (b z : E) := congrArg Subtype.val (q.apply_symm_apply (b z))
    _ = F (s.map z) := atC z
    _ = F (s.parametrization z) := congrArg F (s.map_eq z)
theorem aaUU
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X} {T : Set E}
    (s : oG e S) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) (hT : IsConnected T)
    (π : T → S) (hπ : IsLocalHomeomorph π)
    (p : E → E) (hp : fF p T)
    (anH : ∀ x : T, p x = F (π x)) :
    ∃ P : T ≃ₜ S, (∀ x, P x = π x) ∧
      ∃ H : sphere (0 : V3) 1 ≃ₜ T, H.f8 ∧ H.symm.f8 ∧
        ∀ z, π (H z) = s.parametrization z := by
  let : CompactSpace T := isCompact_iff_compactSpace.mp hp.isCompact
  have hcover := Poincare.Topology.qY0
    hπ hπ.continuous.isProperMap
  exact aaWb s F hF hFi hT π hcover p hp anH
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY
theorem mMw
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (e : ι → Qa X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (B : Qa X E)
    (hB : ∀ i, (e i).symm.trans B ∈ jz E)
    {R S O : Set X} {V C : Set E} (hO : IsOpen O) (hV : IsOpen V)
    (hVT : V ⊆ B.target) (hC : Convex ℝ C)
    (hR : ∀ z ∈ V, B.symm z ∈ R ↔ z ∈ C)
    (A : E →ᵃ[ℝ] ℝ) (hS : ∀ z ∈ V, B.symm z ∈ S ↔ A z = 0)
    {y : X} (hyB : y ∈ B.source) (hyV : B y ∈ V) (hyR : y ∈ R)
    (hyO : y ∈ O) {w : E} (hw : w ∈ interior C) (hAw : A w = A (B y)) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      EqOn H id Oᶜ ∧ (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x ∈ R, H x ∈ interior R ∨ H x = x) ∧ H y ∈ interior R := by
  classical
  let U := V ∩ (B.target ∩ B.symm ⁻¹' O)
  have hU : IsOpen U := hV.inter (B.symm.isOpen_inter_preimage hO)
  have hyU : B y ∈ U := ⟨hyV, B.map_source hyB, by
    simpa only [mem_preimage, B.left_inv hyB] using hyO⟩
  obtain ⟨K,hK,hyK,hKU⟩ := SimplicialComplex.a3s
    isCompact_singleton hU (singleton_subset_iff.mpr hyU)
  have hKV : K.space ⊆ V := fun _ hz => (hKU hz).1
  have hKT : K.space ⊆ B.target := hKV.trans hVT
  have hyC : B y ∈ C := (hR (B y) hyV).mp (by simpa only [B.left_inv hyB] using hyR)
  obtain ⟨G,anu,_,atp,hGA,aWl,hGy⟩ := aaSZ hC
    isOpen_interior hyC (hyK (mem_singleton _)) hw A hAw
  have anQ : EqOn G id K.spaceᶜ := fun _ hz => atp (fun hi => hz (interior_subset hi))
  have mMx : MapsTo G K.space K.space := by
    intro z hz
    by_contra hn
    have heq : G z = z := G.injective (anQ hn)
    exact hn (heq.symm ▸ hz)
  have aaS0 : G.toOpenPartialHomeomorph ∈ jz E := by
    apply G.toOpenPartialHomeomorph.iMM
    intro z _
    obtain ⟨L,hL,hzL,_⟩ := SimplicialComplex.a3s
      (isCompact_singleton : Qf ({z} : Set E)) isOpen_univ (subset_univ _)
    exact ⟨L.space,hzL (mem_singleton _),anu L hL⟩
  obtain ⟨H,hHB,cAH⟩ := B.symm.efT G
    (K.adC hK) hKT anQ
  have eNV {x : X} (hx : x ∈ B.source) : H x = B.symm (G (B x)) := hHB hx
  have yI (i j : ι) :
      (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E :=
    B.symm.eZ2
      (e i).symm (e j).symm G H (K.adC hK) hKT anQ
      hHB cAH aaS0 (hB i) (hB j) (he i j)
  have qXq {z : E} (hz : z ∈ interior C) (hzV : z ∈ V) :
      B.symm z ∈ interior R := by
    have hopen : IsOpen (B.symm '' (interior C ∩ V)) :=
      B.symm.isOpen_image_of_subset_source (isOpen_interior.inter hV)
        (fun _ h => hVT h.2)
    apply (interior_maximal ?_ hopen) (mem_image_of_mem _ ⟨hz,hzV⟩)
    rintro _ ⟨a,ha,rfl⟩
    exact (hR a ha.2).mpr (interior_subset ha.1)
  refine ⟨H,yI,?_,?_,?_,?_,?_⟩
  · intro i j
    have hinv := (jz E).symm (yI j i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using hinv
  · intro x hx
    apply cAH
    rintro ⟨z,hz,rfl⟩
    exact hx (hKU hz).2.2
  · intro x
    by_cases hx : x ∈ B.symm '' K.space
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [eNV (B.map_target (hKT hz)),B.right_inv (hKT hz),
        hS _ (hKV (mMx hz)),hS _ (hKV hz),hGA]
    · rw [show H x = x from cAH hx]
  · intro x hxR
    by_cases hx : x ∈ B.symm '' K.space
    · obtain ⟨z,hz,rfl⟩ := hx
      have hzC := (hR z (hKV hz)).mp hxR
      rw [eNV (B.map_target (hKT hz)),B.right_inv (hKT hz)]
      rcases aWl z hzC with hi | hf
      · exact Or.inl (qXq hi (hKV (mMx hz)))
      · exact Or.inr (congrArg B.symm hf)
    · exact Or.inr (cAH hx)
  · rw [eNV hyB]
    exact qXq hGy (hKV (mMx (interior_subset (hyK (mem_singleton _)))))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "J" => Icc (0 : ℝ) (1 / 8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
theorem ab9H
    (h : (Q ×ˢ J : Set (V3 × ℝ)) ≃ₜ T) (hh : h.f8)
    (hnorm : ∀ z : (Q ×ˢ J : Set (V3 × ℝ)),
      ‖(h z : V3)‖ = 1 - (z : V3 × ℝ).2) :
    ∃ b : Q ≃ₜ Q0, b.f8 ∧ ∀ z : Q,
      (b z : V3) = (h ⟨((z : V3), 1 / 8), ⟨z.property, by norm_num⟩⟩ : V3) := by
  obtain ⟨f, hf, aeh⟩ := hh
  let A : V3 →ᴬ[ℝ] V3 × ℝ :=
    (ContinuousAffineMap.id ℝ V3).prod (ContinuousAffineMap.const ℝ V3 (1 / 8))
  let q : V3 → V3 := f ∘ A
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have hA : fF A K.space :=
    ⟨K, hK, rfl, K.wY A⟩
  have bcg : MapsTo A K.space (Q ×ˢ J) := by
    intro z hz
    refine ⟨hKQ.subset hz, ?_⟩
    change (1 / 8 : ℝ) ∈ J
    norm_num
  have hq : fF q Q := hKQ ▸ hf.comp hA bcg
  have abR (z : Q) : q z =
      (h ⟨((z : V3), 1 / 8), ⟨z.property, by norm_num⟩⟩ : V3) := by
    exact (aeh ⟨((z : V3), 1 / 8), ⟨z.property, by norm_num⟩⟩).symm
  have hqi : InjOn q Q := by
    intro x hx y hy hxy
    rw [abR ⟨x, hx⟩, abR ⟨y, hy⟩] at hxy
    have hp := h.injective (Subtype.ext hxy)
    exact congrArg (fun z : (Q ×ˢ J : Set (V3 × ℝ)) => z.1.1) hp
  have bg8 : q '' Q = Q0 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      apply mem_sphere_zero_iff_norm.mpr
      rw [abR ⟨z, hz⟩, hnorm]
      norm_num
    · intro hx
      have hxnorm : ‖x‖ = 7 / 8 := mem_sphere_zero_iff_norm.mp hx
      have hxT : x ∈ T := by
        change 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1
        rw [hxnorm]
        norm_num
      let w : (Q ×ˢ J : Set (V3 × ℝ)) := h.symm ⟨x, hxT⟩
      have chQ : (w : V3 × ℝ).2 = 1 / 8 := by
        have hn := hnorm w
        change ‖(h (h.symm ⟨x, hxT⟩) : V3)‖ = 1 - (w : V3 × ℝ).2 at hn
        rw [h.apply_symm_apply, hxnorm] at hn
        linarith
      refine ⟨(w : V3 × ℝ).1, w.property.1, ?_⟩
      rw [abR ⟨(w : V3 × ℝ).1, w.property.1⟩]
      have hw : (⟨((w : V3 × ℝ).1, 1 / 8),
          ⟨w.property.1, by norm_num⟩⟩ : (Q ×ˢ J : Set (V3 × ℝ))) = w :=
        Subtype.ext          (Prod.ext rfl chQ.symm)
      rw [hw]
      exact congrArg Subtype.val (h.apply_symm_apply ⟨x, hxT⟩)
  obtain ⟨b, _, atC⟩ := hq.akI hqi
  refine ⟨b.trans (Homeomorph.setCongr bg8), ?_, ?_⟩
  · exact ⟨q, hq, fun z => atC z⟩
  · intro z
    exact (atC z).trans (abR z)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X (Fin 3 → ℝ)} {c : E × ℝ → X}
theorem e5.ehO
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hc : e5 e c (L.space ×ˢ Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    e5 e (fun z => c (z, t)) L.space := by
  let A : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)
  have hA : fF A L.space :=
    ⟨L, hL, rfl, L.wY A⟩
  exact hc.afH L hL hA (fun _ hz => ⟨hz, ht⟩)
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X V3} {R : Set X}
theorem oG.ab9N
    (s : oG e (frontier R))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier R) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x) :
    ∃ q : V3 → E, fF q Q3 ∧
      ∀ x : Q3, q x = (HB.symm (s.parametrization x) : E) := by
  classical
  let q : V3 → E := fun x => if hx : x ∈ Q3 then HB.symm (s.parametrization ⟨x, hx⟩) else 0
  have abR (x : Q3) : q x = (HB.symm (s.parametrization x) : E) := by
    simp only [q, dif_pos x.property]
  have aVd : Qg q Q3 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp s.parametrization.continuous)
    convert h using 1
    funext x
    exact abR x
  have aMB : MapsTo q Q3 L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm (s.parametrization ⟨x, hx⟩)).property
  have e2E : e5 e (fun z => c (z, 0)) L.space :=
    e5.ehO L hL hc (by norm_num)
  have f9a : InjOn (fun z => c (z, 0)) L.space := by
    intro x hx y hy hxy
    have aqI := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    have fO := congrArg Prod.fst aqI
    exact fO
  have cpG : e5 e ((fun z => c (z, 0)) ∘ q) Q3 :=
    s.afd.congr (by
      intro x hx
      change s.map x = c (q x, 0)
      rw [abR ⟨x, hx⟩, hbase, HB.apply_symm_apply]
      exact s.map_eq ⟨x, hx⟩)
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have h := e2E.a4T lV f9a K hK
    (aVd.mono hKQ.subset) (fun _ hx => aMB (hKQ.subset hx))
    (hKQ.symm ▸ cpG)
  exact ⟨q, hKQ ▸ h, abR⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab1Q
    {X G ι : Type*} [Qb X]
    [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (F : X → G)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (awv : InjOn F R) :
    ∃ (P T : SimplicialComplex ℝ G) (b : D ≃ₜ P.space) (u : G → V2),
      P.faces.Finite ∧ T.faces.Finite ∧
      P.space = F '' (j '' D) ∧ T.space = F '' (j '' Q) ∧
      b.f8 ∧ (∀ z : D, (b z : G) = F (j z)) ∧
      fF u P.space ∧
      (∀ z : D, u (F (j z)) = (z : V2)) ∧
      P.space ∩ F '' frontier R = T.space := by
  obtain ⟨_, _, _, _, _, _, oq, _⟩ :=
    arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  let J := K.aVZ D
  have hJ : J.faces.Finite := K.a8i _ hK
  have hJQ : J.space = Q := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have hjK : e5 e j K.space := hKD.symm ▸ hj
  have hjJ : e5 e j J.space :=
    hj.restrict_finite J hJ (hJQ.subset.trans sphere_subset_closedBall)
  have hfD : fF (F ∘ j) D := by
    simpa only [hKD] using hjK.aQN K hK hF
  have hfQ : fF (F ∘ j) Q := by
    simpa only [hJQ] using hjJ.aQN J hJ hF
  have hinj : InjOn (F ∘ j) D := by
    intro x hx y hy hxy
    have f89 : j x = j y := awv (hDR hx) (hDR hy) hxy
    exact congrArg Subtype.val (hemb.injective
      (show (fun z : D => j z) ⟨x, hx⟩ = (fun z : D => j z) ⟨y, hy⟩ from f89))
  obtain ⟨P, hP, hPs⟩ := hfD.a9z
  obtain ⟨T, hT, hTs⟩ := hfQ.a9z
  obtain ⟨b0, hb0, iXv⟩ := hfD.akI hinj
  let b : D ≃ₜ P.space := b0.trans (Homeomorph.setCongr hPs.symm)
  have hb : b.f8 := hb0.trans (Homeomorph.cD4 hPs.symm P hP hPs)
  have atC (z : D) : (b z : G) = F (j z) := iXv z
  obtain ⟨u, hu, aw6⟩ := hb.symm
  have huj (z : D) : u (F (j z)) = (z : V2) := by
    have h := aw6 (b z)
    rw [b.symm_apply_apply, atC] at h
    exact h.symm
  have rqr : P.space = F '' (j '' D) := by rw [hPs, image_comp]
  have czz : T.space = F '' (j '' Q) := by rw [hTs, image_comp]
  refine ⟨P, T, b, u, hP, hT, rqr, czz, hb, atC, hu, huj, ?_⟩
  rw [rqr, czz]
  ext w
  constructor
  · rintro ⟨⟨x, ⟨z, hz, rfl⟩, rfl⟩, y, hy, hyz⟩
    have hyj : y = j z := awv (he.closed.frontier_subset hy) (hDR hz) hyz
    have hzQ : z ∈ Q := (kZ ⟨z, hz⟩).mp (hyj ▸ hy)
    exact ⟨j z, ⟨z, hzQ, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨⟨j z, ⟨z, sphere_subset_closedBall hz, rfl⟩, rfl⟩, ?_⟩
    exact ⟨j z, (kZ ⟨z, sphere_subset_closedBall hz⟩).mpr hz, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem ab1y
    {X : Type*} [Qb X] {R : Set X} {j : V2 → X}
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R) (H : Qa X C3)
    (oq :
      (H.source ⊆ interior R ∧ ∀ x ∈ H.source, x ∈ j '' D ↔ (H x).2 = 0) ∨
      ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0))
    (z : D) (hzH : j z ∈ H.source) :
    ∃ q : Qa (D × ℝ) R,
      (z, (0 : ℝ)) ∈ q.source ∧
      q.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → (q (s, 0) : X) = j s) ∧
      (∀ w ∈ q.source, (H (q w : X)).2 = w.2) ∧
      ∀ w ∈ q.source, (q w : X) ∈ j '' D ↔ w.2 = 0 := by
  let S : Set R := (Subtype.val : R → X) ⁻¹' (j '' D)
  let f : D → S := fun a => ⟨⟨j a, hDR a.property⟩, ⟨a, a.property, rfl⟩⟩
  have hf : Topology.IsEmbedding f := by
    have hval : Topology.IsEmbedding (fun y : S => ((y : R) : X)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    exact hval.of_comp_iff.mp hemb
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hay⟩ := y.property
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hay)⟩
  let b : D ≃ₜ S := hf.toHomeomorphOfSurjective hsurj
  have hb (a : D) : ((b a : R) : X) = j a := rfl
  have hbx : ((b z : R) : X) ∈ H.source := by rw [hb]; exact hzH
  obtain ⟨q0, hzq0, hq0H, dg6, ab1L, ab1M⟩ :
      ∃ q0 : Qa (S × ℝ) R,
        (b z, (0 : ℝ)) ∈ q0.source ∧
        q0.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
        (∀ s, (s, (0 : ℝ)) ∈ q0.source → q0 (s, 0) = (s : R)) ∧
        (∀ w ∈ q0.source, (H (q0 w : X)).2 = w.2) ∧
        ∀ w ∈ q0.source, (q0 w : X) ∈ j '' D ↔ w.2 = 0 := by
    rcases oq with ⟨lU, adH⟩ | ⟨wD, iVk⟩
    · apply rqn H (univ : Set (ℝ × ℝ))
        ?_ ?_ (b z) hbx
      · intro x hx
        exact ⟨fun _ => mem_univ _, fun _ => interior_subset (lU hx)⟩
      · intro x hx
        exact (adH x hx).trans ⟨fun h => ⟨mem_univ _, h⟩, And.right⟩
    · exact rqn H {p : ℝ × ℝ | 0 ≤ p.1}
        wD iVk (b z) hbx
  let p := b.prodCongr (Homeomorph.refl ℝ)
  let q := p.toOpenPartialHomeomorph.trans q0
  refine ⟨q, ⟨mem_univ _, hzq0⟩, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => hq0H hy.1
  · intro a ha
    change (q0 (b a, (0 : ℝ)) : X) = j a
    rw [dg6 (b a) ha.2]
    exact hb a
  · intro w hw
    exact ab1L (p w) hw.2
  · intro w hw
    exact ab1M (p w) hw.2
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Jo" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
theorem ach8 (B : E → E)
    (hB : fF B (Q ×ˢ J)) (hBi : InjOn B (Q ×ˢ J))
    (hBm : MapsTo B (Q ×ˢ J) (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hBc : ∀ z ∈ Q, B (z, 0) = (z, 0))
    (hBo : IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
      (B '' (Q ×ˢ Jo)))) :
    ∃ g : E → E, fF g (D ×ˢ J) ∧ InjOn g (D ×ˢ J) ∧
      MapsTo g (D ×ˢ J) (D ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ z ∈ D ×ˢ J, (g z).1 ∈ Q ↔ z.1 ∈ Q) ∧
      (∀ z ∈ Q, ∀ t ∈ J, g (z, t) = B (z, t)) ∧
      (∀ z ∈ D, g (z, 0) = (z, 0)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 / 4 →
        IsOpen ((Subtype.val : (D ×ˢ I : Set E) → E) ⁻¹'
          (g '' (D ×ˢ Ioo (-v) v))) := by
  let P := rwJ
  have aCk : MapsTo B (Q ×ˢ J) (frontier (D ×ˢ I)) := by
    intro z hz
    have hb := hBm hz
    rw [gdQ]
    exact Or.inl ⟨hb.1, by linarith [hb.2.1], by linarith [hb.2.2]⟩
  have hcenter (z : V2) (hz : z ∈ Q) : B (z, 0) = P.map (z, 0) := by
    rw [hBc z hz, rwK]
    simp only [mul_zero]
  have hopen : IsOpen ((Subtype.val : frontier (D ×ˢ I) → E) ⁻¹'
      (B '' (Q ×ˢ Jo))) := by
    apply acif ?_ hBo
    rintro _ ⟨z, hz, rfl⟩
    have hb := hBm ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    exact ⟨hb.1, by linarith [hb.2.1], by linarith [hb.2.2]⟩
  have sW : MapsTo B (Q ×ˢ J) (P.map '' (D ×ˢ Ioo (-1 : ℝ) 1)) := by
    intro z hz
    have hb := hBm hz
    refine ⟨((B z).1, 2 * (B z).2), ⟨sphere_subset_closedBall hb.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hb.2.1, hb.2.2]
    · rw [rwK]
      exact Prod.ext rfl (by ring)
  obtain ⟨g, hg, hgi, hgm, hgb, hgl, hgc⟩ :=
    afP.acig P
      achY B hB hBi aCk hcenter hopen
      (by norm_num : (0 : ℝ) < 1 / 4) le_rfl sW
  have htime : MapsTo g (D ×ˢ J) (D ×ˢ Ioo (-1 : ℝ) 1) := by
    intro z hz
    have hin := hgm hz
    refine ⟨hin.1, ?_⟩
    by_cases hzQ : z.1 ∈ Q
    · have heq : g z = B z := hgl z.1 hzQ z.2 hz.2
      rw [heq]
      have hb := hBm ⟨hzQ, hz.2⟩
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    · constructor
      · by_contra hn
        have ht : (g z).2 = -1 := le_antisymm (not_lt.mp hn) hin.2.1
        apply hzQ ((hgb z hz).mp ?_)
        rw [gdQ]
        exact Or.inr ⟨hin.1, Or.inl ht⟩
      · by_contra hn
        have ht : (g z).2 = 1 := le_antisymm hin.2.2 (not_lt.mp hn)
        apply hzQ ((hgb z hz).mp ?_)
        rw [gdQ]
        exact Or.inr ⟨hin.1, Or.inr ht⟩
  refine ⟨g, hg, hgi, htime, ?_, hgl, ?_, ?_⟩
  · intro z hz
    constructor
    · intro hq
      apply (hgb z hz).mp
      rw [gdQ]
      exact Or.inl ⟨hq, (hgm hz).2⟩
    · intro hq
      have heq : g z = B z := hgl z.1 hq z.2 hz.2
      rw [heq]
      exact (hBm ⟨hq, hz.2⟩).1
  · intro z hz
    exact hgc ⟨z, hz⟩
  · intro v hv cbM
    have hsub : D ×ˢ Icc (-v) v ⊆ D ×ˢ J := by
      intro z hz
      exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hball := (arl (ι := Fin 2)).prod
      (aa2 (show -v < v by linarith))
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := hball
    have hgv : fF g (D ×ˢ Icc (-v) v) :=
      hKS ▸ hg.restrict K hK (hKS.subset.trans hsub)
    exact afP.m5b
      ndm ach2 hv g hgv
      (hgi.mono hsub) (fun z hz => hgm (hsub hz)) (fun z hz => hgb z (hsub hz))
end PoincareMT.aY
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bVn
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
local notation "Piece" => cXb
local notation "Index" => (Piece ⊕ Bool)
open aef
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  (H : bVn s D)
noncomputable def bgv {X : Type*} (f : P2 → X) (τ : C3 → X) : Index → P2 → X
  | .inl _ => f
  | .inr b => τ ∘ alternate (1 / 4) b
theorem acAy {X : Type*} (f : P2 → X) (τ : C3 → X)
    (hdisj : Disjoint (range pL) (range pR))
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (i j : Index) (x : H.aqs i) (y : H.aqs j)
    (hxy : H.dil i x = H.dil j y) :
    bgv f τ i x = bgv f τ j y := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst j
        change f x = f y
        exact congrArg f (congrArg (fun z : s.aUK i => (z : P2))
          ((s.ngr i).injective hxy))
      · exact (s.ngs hij _ _ hxy).elim
    | inr b => exact s.rCn f τ hA hL hR hC i b _ _ hxy
  | inr b =>
    cases j with
    | inl i => exact (s.rCn f τ hA hL hR hC i b _ _ hxy.symm).symm
    | inr d => exact s.acAz τ hdisj b d x y hxy
theorem acAA
    {F X ι : Type*} [Qc F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qa X F) {f : P2 → X} {τ : C3 → X}
    (hf : ∀ i, e5 e f (s.aUK i \ interior D))
    (hτ : e5 e τ iG) (i : Index) :
    e5 e (bgv f τ i) (H.aqs i) := by
  cases i with
  | inl i => exact hf i
  | inr b =>
    have hmap := (iRw (1 / 4) b).2
    have hcopy := hmap
    obtain ⟨K, hK, hKs, _⟩ := hcopy
    have hr : fF (alternate (1 / 4) b) K.space := hKs.symm ▸ hmap
    have hm : MapsTo (alternate (1 / 4) b) K.space iG :=
      hKs.symm ▸ (b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2
    simpa only [hKs, bgv, aqs] using hτ.afH K hK hr hm
theorem acz4
    {F X ι : Type*} [Qc F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qa X F)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hS : ∀ i, c8 P2 (s.aUK i) (frontier (s.aUK i)))
    (hD : c8 P2 D (frontier D))
    {f : P2 → X} {τ : C3 → X}
    (hf : ∀ i, e5 e f (s.aUK i \ interior D))
    (hτ : e5 e τ iG)
    (hdisj : Disjoint (range pL) (range pR))
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    ∃ g : P2 → X,
      e5 e g (T \ interior H.carrier) ∧
      (∀ i (x : H.aqs i), g (H.dil i x) = bgv f τ i x) ∧
      g '' (T \ interior H.carrier) = ⋃ i, bgv f τ i '' H.aqs i := by
  choose K hK hKs using H.cMt hS hD
  choose c hc hcv using H.rCo hS hD
  have hcK (i : Index) : fF (c i) (K i).space := hKs i ▸ hc i
  have hci (i : Index) : InjOn (c i) (K i).space := by
    intro x hx y hy hxy
    apply congrArg Subtype.val ((H.rCp i).injective (Subtype.ext
      ((hcv i ⟨x, (hKs i).subset hx⟩).trans
        (hxy.trans (hcv i ⟨y, (hKs i).subset hy⟩).symm))))
  have hfK (i : Index) : e5 e (bgv f τ i) (K i).space :=
    hKs i ▸ H.acAA e hf hτ i
  have hagree (i j : Index) (x : P2) (hx : x ∈ (K i).space)
      (y : P2) (hy : y ∈ (K j).space) (hxy : c i x = c j y) :
      bgv f τ i x = bgv f τ j y :=
    H.acAy f τ hdisj hA hL hR hC i j
      ⟨x, (hKs i).subset hx⟩ ⟨y, (hKs j).subset hy⟩
      (Subtype.ext ((hcv i ⟨x, (hKs i).subset hx⟩).trans
        (hxy.trans (hcv j ⟨y, (hKs j).subset hy⟩).symm)))
  have himage (i : Index) : c i '' (K i).space =
      range (fun x : H.aqs i => (H.dil i x : P2)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (hKs i).subset hx⟩, hcv i _⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hKs i).symm.subset x.property, (hcv i x).symm⟩
  have hcover : (⋃ i, c i '' (K i).space) = T \ interior H.carrier := by
    simpa only [himage] using H.rCq
  obtain ⟨g, hg, aas, him, _⟩ :=
    acAl e he K c hcK hci (bgv f τ) hfK hagree (f 0)
  refine ⟨g, hcover ▸ hg, ?_, ?_⟩
  · intro i x
    rw [hcv]
    exact aas i x ((hKs i).symm.subset x.property)
  · rw [hcover] at him
    simpa only [hKs] using him
end PoincareMT.aY.dO.bVn
end
section
open Set Geometry
namespace PoincareMT.aY.dO.bRr
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
variable {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
def rCe (t : I01) : P2 := c false ((t : ℝ), adl (!E.s0))
def ngi (t : I01) : P2 := c true ((t : ℝ), adl E.s1)
def ngj (t : I01) : P2 := c false ((t : ℝ), adl E.s0)
def rCf (t : I01) : P2 := c true ((t : ℝ), adl (!E.s1))
theorem i2N (i : cXb) :
    c8 P2 (E.chain.aUK i) (frontier (E.chain.aUK i)) := by
  cases i
  · exact (E.aP1.aGR rfl).symm ▸ E.aP1
  · exact (E.gZu.aGR rfl).symm ▸ E.gZu
  · exact (E.gZv.aGR rfl).symm ▸ E.gZv
theorem bUc (i : cXb) : E.chain.aUK i ⊆ T := by
  intro x hx
  apply E.cover.subset
  cases i
  · exact Or.inl (Or.inl (Or.inl hx))
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inl (Or.inr hx)
theorem acz5
    {X ι : Type*} [Qb X] {e : ι → Qa X (Fin 3 → ℝ)}
    {f : P2 → X} (hD : c8 P2 D (frontier D))
    (hf : e5 e f (T \ interior D)) (i : cXb) :
    e5 e f (E.chain.aUK i \ interior D) := by
  obtain ⟨K, hK, hKs⟩ := E.hole.cMt E.i2N hD (.inl i)
  have hsub : K.space ⊆ T \ interior D := by
    intro x hx
    have hh := hKs.subset hx
    exact ⟨E.bUc i hh.1, hh.2⟩
  simpa only [hKs, bVn.aqs] using hf.restrict_finite K hK hsub
theorem d0K (j b : Bool) :
    c j '' arm (adl b) = range (fun t : I01 ↦ c j ((t : ℝ), adl b)) := by
  ext x
  constructor
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have he : u = adl b := hu
    subst u
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨((t : ℝ), adl b), ⟨t.property, rfl⟩, rfl⟩
theorem ksR {X : Type*} {f : P2 → X} {τ : C3 → X}
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1)) (t : I01) :
    f (E.rCe t) = (τ ∘ aBL E.s0 E.s1) ((-1, 1), t) ∧
    f (E.ngi t) = (τ ∘ aBL E.s0 E.s1) ((-1, -1), t) ∧
    f (E.ngj t) = (τ ∘ aBL E.s0 E.s1) ((1, -1), t) ∧
    f (E.rCf t) = (τ ∘ aBL E.s0 E.s1) ((1, 1), t) :=
  iRH f (c false) (c true) τ h0 h1 E.s0 E.s1 t
theorem ngl {X : Type*} {f : P2 → X} {τ : C3 → X}
    (kL : (T \ interior D) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source) :
    (E.first \ interior D) ∩ f ⁻¹' ((τ ∘ aBL E.s0 E.s1) '' iG) = range E.rCe ∧
    (E.middle \ interior D) ∩ f ⁻¹' ((τ ∘ aBL E.s0 E.s1) '' iG) =
      range E.ngi ∪ range E.ngj ∧
    (E.last \ interior D) ∩ f ⁻¹' ((τ ∘ aBL E.s0 E.s1) '' iG) = range E.rCf := by
  have arT (V W : Set P2) (j : Bool) (kS : c j '' source ∩ V = W) :
      (V \ interior D) ∩ (c j '' source) = W := by
    ext x
    constructor
    · intro hx
      exact kS.subset ⟨hx.2, hx.1.1⟩
    · intro hx
      have hh := kS.symm.subset hx
      have hs : x ∈ c false '' source ∪ c true '' source := by
        cases j
        · exact Or.inl hh.1
        · exact Or.inr hh.1
      exact ⟨⟨hh.2, (kL.symm.subset hs).1.2⟩, hh.1⟩
  have hA0 := arT E.first _ false E.rB5
  have hM0 := arT E.middle _ false E.rB6
  have hM1 := arT E.middle _ true E.rB9
  have hC1 := arT E.last _ true E.rCa
  have hA1 : (E.first \ interior D) ∩ (c true '' source) = ∅ :=
    (E.rB8.mono_left sdiff_subset).eq_bot
  have hC0 : (E.last \ interior D) ∩ (c false '' source) = ∅ :=
    (E.rB7.mono_left sdiff_subset).eq_bot
  have hsub (i : cXb) :
      E.chain.aUK i \ interior D ⊆ T \ interior D :=
    fun x hx ↦ ⟨E.bUc i hx.1, hx.2⟩
  have hA := e2x kL (hsub .first) hA0 hA1
  have hM := e2x kL (hsub .middle) hM0 hM1
  have hC := e2x kL (hsub .last) hC0 hC1
  rw [iOR]
  refine ⟨?_, ?_, ?_⟩
  · change _ = range (fun t : I01 ↦ c false ((t : ℝ), adl (!E.s0)))
    simpa only [union_empty, d0K, bBA.aUK] using hA
  · change _ = range (fun t : I01 ↦ c true ((t : ℝ), adl E.s1)) ∪
      range (fun t : I01 ↦ c false ((t : ℝ), adl E.s0))
    simpa only [d0K, union_comm, bBA.aUK] using hM
  · change _ = range (fun t : I01 ↦ c true ((t : ℝ), adl (!E.s1)))
    simpa only [empty_union, d0K, bBA.aUK] using hC
end PoincareMT.aY.dO.bRr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
def gex : P2 →ᴬ[ℝ] P2 :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ P2 1)
theorem rBX : MapsTo gex Sq source := by
  intro z hz
  refine ⟨hz.2, ?_⟩
  change -1 ≤ 2 * z.1 - 1 ∧ 2 * z.1 - 1 ≤ 1
  constructor <;> linarith [hz.1.1, hz.1.2]
theorem aczi : Function.Injective gex := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x.2 = y.2 at h₁
  change 2 * x.1 - 1 = 2 * y.1 - 1 at h₂
  exact Prod.ext (by linarith) h₁
theorem aczj : fF gex Sq := by
  have afm := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := afm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  exact hKs ▸ (K.wY gex).afb hK
noncomputable def bZc (positive : Bool) : P2 → C3 :=
  strip (1 / 4) positive ∘ gex
theorem aczk (positive : Bool) :
    fF (bZc positive) Sq :=
  (iRw (1 / 4) positive).1.comp
    aczj rBX
theorem gZr (positive : Bool) : MapsTo (bZc positive) Sq iG :=
  (b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) positive).1.comp
    rBX
theorem rBY (positive : Bool) (t : I) :
    bZc positive (0, t) = strip 0 positive (t, -1) := by
  change strip (1 / 4) positive (t, 2 * 0 - 1) = _
  norm_num only
  exact (kkh positive (t, -1) (by norm_num : (1 / 4 : ℝ) ≤ |(-1 : ℝ)|)).1
theorem rBZ (positive : Bool) (t : I) :
    bZc positive (1, t) = strip 0 positive (t, 1) := by
  change strip (1 / 4) positive (t, 2 * 1 - 1) = _
  norm_num only
  exact (kkh positive (t, 1) (by norm_num : (1 / 4 : ℝ) ≤ |(1 : ℝ)|)).1
theorem aczl {X : Type*} {τ : C3 → X}
    (hτ : InjOn τ iG) (positive : Bool) : InjOn (τ ∘ bZc positive) Sq := by
  intro x hx y hy h
  apply aczi
  exact (mRA (1 / 4) positive).1.injective
    (hτ (gZr positive hx) (gZr positive hy) h)
theorem aczm
    {F X ι : Type*} [Qc F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    {e : ι → Qa X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {d : P2 → X} {τ : C3 → X}
    (hd : e5 e d Sq) (hτ : e5 e τ iG)
    (positive : Bool)
    (hleft : ∀ t : I, d (0, t) = τ (strip 0 positive (t, -1)))
    (hright : ∀ t : I, d (1, t) = τ (strip 0 positive (t, 1))) :
    ∃ g : P2 → X, e5 e g (m9 8 1) ∧
      Nonempty (bjV ![d, τ ∘ bZc positive] g) := by
  have hq : e5 e (τ ∘ bZc positive) Sq := by
    obtain ⟨K, hK, hKs, bG5⟩ := aczk positive
    simpa only [hKs] using hτ.afH K hK
      ⟨K, hK, rfl, bG5⟩ (hKs.symm ▸ gZr positive)
  apply aczn lV ![d, τ ∘ bZc positive]
  · intro j
    fin_cases j <;> assumption
  · intro t
    change d (0, t) = τ (bZc positive (0, t))
    rw [rBY]
    exact hleft t
  · intro t
    change d (1, t) = τ (bZc positive (1, t))
    rw [rBZ]
    exact hright t
theorem aczo
    {X : Type*} {d g : P2 → X} {τ : C3 → X} (positive : Bool)
    (C : bjV ![d, τ ∘ bZc positive] g)
    (hτ : InjOn τ iG)
    (hpre : ∀ z : Sq, d z ∈ τ '' iG ↔ (z : P2).1 = 0 ∨ (z : P2).1 = 1)
    (hleft : ∀ t : I, d (0, t) = τ (strip 0 positive (t, -1)))
    (hright : ∀ t : I, d (1, t) = τ (strip 0 positive (t, 1))) :
    {x : P2 | x ∈ m9 8 1 ∧
      ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
    (fun z : Sq ↦ (C.chart 0 z : P2)) ''
      {u : Sq | ∃ v : Sq, v ≠ u ∧ d v = d u} := by
  apply C.aczp hpre
  · intro z hz
    exact ⟨bZc positive z, gZr positive hz, rfl⟩
  · exact aczl hτ positive
  · intro t
    change d (0, t) = τ (bZc positive (0, t))
    rw [rBY]
    exact hleft t
  · intro t
    change d (1, t) = τ (bZc positive (1, t))
    rw [rBZ]
    exact hright t
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem acy4
    {X J : Type*} [Finite J] {S Q₀ Q₁ : Set P2} {f : P2 → X} {τ : C3 → X}
    (c : Bool → P2 → P2) (hcS : ∀ i, MapsTo (c i) source S)
    (hci : ∀ i, InjOn (c i) source)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (o9 : ∀ i z, z ∈ source → (c i z ∈ Q₀ ↔ z.1 = 0))
    (E : Fin 2 → Set P2) (H : ∀ j, Sq ≃ₜ E j) (sign : Fin 2 → Bool → Bool)
    (hES : ∀ j, E j ⊆ S) (hEdis : Disjoint (E 0) (E 1))
    (hcover : (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = S)
    (kS : ∀ j i, E j ∩ (c i '' source) = c i '' arm (adl (sign j i)))
    (hHo : ∀ j (z : Sq), (H j z : P2) ∈ Q₀ ↔ (z : P2).2 = 0)
    (hHi : ∀ j (z : Sq), (H j z : P2) ∈ Q₁ ↔ (z : P2).2 = 1)
    (U : J → Set P2) (mate : J → J) (ae4 : aac f S → aac f S)
    (hUcover : ⋃ k, U k = aac f S)
    (hcompact : ∀ k, Qf (U k)) (hconnected : ∀ k, IsConnected (U k))
    (hdisjoint : Pairwise (fun k l ↦ Disjoint (U k) (U l)))
    (bYS : ∀ x : aac f S, f x = f (ae4 x))
    (hne : ∀ x : aac f S, (x : P2) ≠ ae4 x)
    (hunique : ∀ (x : aac f S) y, y ∈ S → f x = f y → (x : P2) ≠ y →
      y = (ae4 x : P2))
    (avi : ∀ k (x : aac f S), (x : P2) ∈ U k → (ae4 x : P2) ∈ U (mate k))
    (selected : Bool → J) (hcenter : ∀ i, c i '' arm 0 = U (selected i))
    {maps : Fin 2 → Fin 2 → P2 → X} {g : Fin 2 → P2 → X}
    (C : ∀ j, bjV (maps j) (g j))
    (aEM : ∀ j, {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g j y = g j x} =
      (fun z : Sq ↦ ((C j).chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ f (H j v) = f (H j u)}) :
    ∀ j, aQS (g j) (m9 8 1)
        {x | depth 8 x = -1 ∨ depth 8 x = 1} < aQS f S (Q₀ ∪ Q₁) ∧
      aTY (g j) (m9 8 1)
        {x | depth 8 x = -1 ∨ depth 8 x = 1} ≤ aTY f S (Q₀ ∪ Q₁) := by
  have hU (k : J) : U k ⊆ aac f S := by
    rw [← hUcover]
    exact subset_iUnion U k
  obtain ⟨oL, a3i⟩ := aczL
    c hcS hci hdis hτ h0 h1 kL E H sign hEdis hcover kS U hU
      hconnected hdisjoint selected hcenter
  have hiQ : (U (selected false) ∩ (Q₀ ∪ Q₁)).Nonempty := by
    refine ⟨c false (0, 0), ?_, Or.inl ?_⟩
    · exact (hcenter false).subset ⟨(0, 0), ⟨by norm_num, rfl⟩, rfl⟩
    · exact (o9 false (0, 0) (by norm_num [source])).mpr rfl
  intro j
  exact mRu U mate ae4 rfl hUcover
    hcompact hconnected hdisjoint bYS hne hunique avi (hES j) (oL j)
    ((C j).cW7 (H j)) ((C j).ksO (H j))
    ((C j).ngf (H j))
    ((C j).ksN (H j) f (aEM j))
    ((C j).aczu (H j) (hHo j) (hHi j))
    (selected false) hiQ (a3i j false).2
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH5
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
  {S Q : Set E} {R : Set X}
instance (M : aH5 e f S Q R) : Finite M.Index := M.dsM
def ekb (M : aH5 e f S Q R) :
    aac f S ≃ₜ aac f S :=
  (Homeomorph.setCongr M.space.symm).trans (M.ae4.trans (Homeomorph.setCongr M.space))
theorem ksJ (M : aH5 e f S Q R)
    (x : aac f S) : f x = f (M.ekb x) :=
  (M.value ⟨x, M.space.symm.subset x.property⟩).symm
theorem ksK (M : aH5 e f S Q R)
    (x : aac f S) : (x : E) ≠ M.ekb x :=
  (M.free ⟨x, M.space.symm.subset x.property⟩).symm
theorem geu (M : aH5 e f S Q R)
    (x : aac f S) (y : E) (hy : y ∈ S)
    (hval : f x = f y) (hne : (x : E) ≠ y) :
    y = (M.ekb x : E) :=
  M.unique ⟨x, M.space.symm.subset x.property⟩ y hy hne hval
theorem rBP (M : aH5 e f S Q R)
    (i : M.Index) (x : aac f S) (hx : (x : E) ∈ M.pieces i) :
    (M.ekb x : E) ∈ M.pieces (M.mate i) :=
  (M.bU3 i ⟨x, M.space.symm.subset x.property⟩).mp hx
end PoincareMT.aY.dO.Annuli.aH5
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw2
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (K₀ A₀ : SimplicialComplex ℝ V) (hK₀ : K₀.faces.Finite) (hA₀ : A₀.faces.Finite)
    (e3m : A₀.space ⊆ K₀.space)
    (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : V → t.Carrier} (hj : e5 t.charts j K₀.space)
    (hji : IsEmbedding (fun x : K₀.space => j x))
    (hjR : MapsTo j K₀.space (t.projection ⁻¹' R))
    (kZ : ∀ x : K₀.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V) ∈ A₀.space)
    (hjF : ∀ x : A₀.space, t.projection (j x) ∈ wS) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V),
      IsOpen W ∧ wS = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = K₀.space ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = A₀.space ∧
      (∀ σ ∈ K.faces, (∀ v ∈ σ, v ∈ A.vertices) → σ ∈ A.faces) ∧
      ∀ σ ∈ K.faces,
        ∃ (x : K₀.space) (Q : Qa t.Carrier V3)
          (B : Qa s.Carrier V3)
          (a : ℝ) (J : SimplicialComplex ℝ V3),
          j x ∈ Q.source ∧ InjOn (step.projection ∘ step.inclusion) Q.source ∧
          (∀ k, (t.charts k).symm.trans Q ∈ jz V3) ∧
          (∀ l, (s.charts l).symm.trans B ∈ jz V3) ∧
          Q.target = B.target ∧
          (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
          MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
          EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
          0 < a ∧ J.faces.Finite ∧ J.space = closedBall (Q (j x)) (3 * a) ∧
          J.space ⊆ Q.target ∧
          closure (ball (Q (j x)) a) ⊆ ball (Q (j x)) (2 * a) ∧
          closure (ball (Q (j x)) (2 * a)) ⊆ interior J.space ∧
          (σ ∈ A.faces → Q.source ⊆ t.projection ⁻¹' W) ∧
          (B.source ⊆ interior (s.projection ⁻¹' R) ∨
            ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
              ell.contLinear v = 1 ∧ ell (Q (j x)) = 0 ∧
              (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
              ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) ∧
          (∀ z ∈ convexHull ℝ (σ : Set V),
            j z ∈ Q.source ∧ Q (j z) ∈ ball (Q (j x)) a) ∧
          InjOn (step.projection ∘ step.inclusion ∘ j) (convexHull ℝ (σ : Set V)) := by
  classical
  obtain ⟨W, hW, hFW⟩ := mXr hF hopen
  have hpoint (x : K₀.space) := step.acw4 he hW (hjR x.property)
    (fun hx => (hFW.subset (hjF ⟨x, (kZ x).mp hx⟩)).2)
  choose Q B a J hxQ hinj hQ hB htarget hval hmaps hinv ha hJ hJs hJQ
    cQ abo lU hmark oq using hpoint
  let U (x : K₀.space) : Set K₀.space := (fun z : K₀.space => j z) ⁻¹'
    ((Q x).source ∩ (Q x) ⁻¹' ball (Q x (j x)) (a x))
  have hjc : Qe (fun z : K₀.space => j z) :=
    hj.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hU (x : K₀.space) : IsOpen (U x) :=
    ((Q x).isOpen_inter_preimage isOpen_ball).preimage hjc
  have hcover (x : K₀.space) : ∃ y : K₀.space, x ∈ U y :=
    ⟨x, hxQ x, mem_ball_self (ha x)⟩
  obtain ⟨K, A, hK, iPr, hA, hAK, hAs, kL, q7⟩ :=
    K₀.mWR A₀ hK₀ hA₀ e3m U hU hcover
  have hKs := iPr.aaN
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL, ?_⟩
  intro σ hσ
  obtain ⟨x, hx⟩ := q7 σ hσ
  have ksB.space : convexHull ℝ (σ : Set V) ⊆ K₀.space :=
    (K.convexHull_subset_space hσ).trans hKs.subset
  have n8 : ∀ z ∈ convexHull ℝ (σ : Set V),
      j z ∈ (Q x).source ∧ Q x (j z) ∈ ball (Q x (j x)) (a x) :=
    fun z hz => hx ⟨z, ksB.space hz⟩ hz
  refine ⟨x, Q x, B x, a x, J x, hxQ x, hinj x, hQ x, hB x, htarget x,
    hval x, hmaps x, hinv x, ha x, hJ x, hJs x, hJQ x, cQ x, abo x,
    ?_, oq x, n8, ?_⟩
  · intro hσA
    apply hmark x
    refine ⟨subset_closure (hjR x.property), ?_⟩
    intro aga
    obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hσ
    have nfS : z ∈ convexHull ℝ (σ : Set V) := subset_convexHull ℝ _ hz
    have brL : z ∈ A₀.space := hAs.subset (A.convexHull_subset_space hσA nfS)
    have avH := (kZ ⟨z, ksB.space nfS⟩).mpr brL
    exact avH.2 (lU x aga (n8 z nfS).1)
  · intro u hu v hv huv
    have hjuv : j u = j v := (hinj x) (n8 u hu).1 (n8 v hv).1 huv
    have heq : (⟨u, ksB.space hu⟩ : K₀.space) = ⟨v, ksB.space hv⟩ := hji.injective hjuv
    exact congrArg Subtype.val heq
end Geometry.aaU
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "A" => (ℝ × ℝ)
theorem rBG (S : Set A) (z : S) :
    ∃ (q : Qa S V2) (F : A → V2),
      q.source = Subtype.val ⁻¹' interior S ∧
      (∀ x : S, q x = F x) ∧
      k7 F (interior S) ∧
      k7 (fun v => (q.symm v : A)) q.target := by
  classical
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let g : V2 → S := fun v => if hv : c v ∈ S then ⟨c v, hv⟩ else z
  have hgv (v : V2) (hv : c v ∈ interior S) : (g v : A) = c v := by
    simp only [g, dif_pos (interior_subset hv)]
  let q : Qa S V2 :=
    { toFun := fun x => c.symm x
      invFun := g
      source := Subtype.val ⁻¹' interior S
      target := c ⁻¹' interior S
      map_source' := by intro x hx; simpa only [mem_preimage, c.apply_symm_apply] using hx
      map_target' := by intro v hv; change (g v : A) ∈ interior S; rwa [hgv v hv]
      left_inv' := by
        intro x hx
        apply Subtype.ext
        rw [hgv _ (by simpa only [mem_preimage, c.apply_symm_apply] using hx), c.apply_symm_apply]
      right_inv' := by
        intro v hv
        rw [hgv v hv, c.symm_apply_apply]
      continuousOn_toFun := (c.symm.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        apply c.continuous.continuousOn.congr
        intro v hv
        exact hgv v hv
      open_source := isOpen_interior.preimage continuous_subtype_val
      open_target := isOpen_interior.preimage c.continuous }
  refine ⟨q, c.symm, rfl, fun _ => rfl, ?_, ?_⟩
  · exact adV c.symm.toContinuousLinearMap.toContinuousAffineMap
      isOpen_interior
  · apply (adV c.toContinuousLinearMap.toContinuousAffineMap
      q.open_target).congr
    intro v hv
    exact (hgv v hv).symm
theorem acxM
    {X ι : Type*} [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (K : SimplicialComplex ℝ A) (hK : K.faces.Finite)
    {f : A → X} (hf : e5 e f K.space)
    (hemb : IsEmbedding (fun x : K.space => f x))
    (G : Qa X (Fin 3 → ℝ))
    (lV : ∀ i, (e i).symm.trans G ∈ jz (Fin 3 → ℝ))
    (z : K.space) (hz : (z : A) ∈ interior K.space) (hzG : f z ∈ G.source)
    {W : Set X} (hW : IsOpen W) (hzW : f z ∈ W) :
    ∃ H : Qa X ((ℝ × ℝ) × ℝ),
      f z ∈ H.source ∧ H.source ⊆ W ∩ G.source ∧
      H.target = interior (alF.box 1) ∧ H (f z) = 0 ∧
      (∀ x ∈ H.source, x ∈ f '' K.space ↔ (H x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
  obtain ⟨q, F, hqs, _, _, hqi⟩ := rBG K.space z
  exact q7A K hK hf hemb G lV z hzG q
    (hqs.symm.subset hz) hqi hW hzW
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem aH5.mZF
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E} {e : ι → Qa X V3}
    {f : E → X} {R : Set X} (old : aH5 e f aqs a3C R)
    (x : aac f aqs) :
    ∃ U : Set aqs, IsOpen U ∧ (⟨x, x.property.1⟩ : aqs) ∈ U ∧
      InjOn (fun y : aqs ↦ f y) U := by
  obtain ⟨y, hy, hxy, hne⟩ := x.property.2
  obtain ⟨C⟩ := old.crossings x x.property.1 y hy hne hxy
  have ajQ (B : Set E) (hBo : IsOpen ((Subtype.val : aqs → E) ⁻¹' B))
      (hBi : IsEmbedding (fun y : B ↦ f y)) (hx : (x : E) ∈ B) :
      ∃ U : Set aqs, IsOpen U ∧ (⟨x, x.property.1⟩ : aqs) ∈ U ∧
        InjOn (fun y : aqs ↦ f y) U := by
    refine ⟨Subtype.val ⁻¹' B, hBo, hx, ?_⟩
    intro a ha b hb hab
    exact Subtype.ext (congrArg (Subtype.val : B → E) (hBi.injective
      (show (fun y : B ↦ f y) ⟨a, ha⟩ = (fun y : B ↦ f y) ⟨b, hb⟩ from hab)))
  rcases C.labels with h | h
  · exact ajQ C.left C.bEg C.brY h.1
  · exact ajQ C.right C.bEh C.brZ h.1
theorem aH5.iVK
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {A W : Set E}
    {region : Set X} (old : aH5 e f aqs a3C region)
    (hf : e5 e f aqs) (hA : Qf A)
    (hAG : A ⊆ aac f aqs) (hinj : InjOn f A)
    (hW : IsOpen ((Subtype.val : aqs → E) ⁻¹' W)) (hAW : A ⊆ W) :
    ∃ (P : SimplicialComplex ℝ E) (U : Set aqs),
      P.faces.Finite ∧ P.space ⊆ aqs ∩ W ∧
      IsOpen U ∧ (Subtype.val : aqs → E) ⁻¹' A ⊆ U ∧
      Subtype.val '' U ⊆ P.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ e5 e f P.space := by
  have hAD : A ⊆ aqs := fun _ hx ↦ (hAG hx).1
  have dtE : (Subtype.val : aqs → E) '' ((Subtype.val : aqs → E) ⁻¹' A) = A :=
    image_preimage_eq_iff.mpr (fun x hx ↦ ⟨⟨x, hAD hx⟩, rfl⟩)
  have hAc : Qf ((Subtype.val : aqs → E) ⁻¹' A) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (dtE.symm ▸ hA)
  have hfc : Qe (fun x : aqs ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  have hinj' : InjOn (fun x : aqs ↦ f x) ((Subtype.val : aqs → E) ⁻¹' A) :=
    fun _ hx _ hy hxy ↦ Subtype.ext (hinj hx hy hxy)
  obtain ⟨V, hVo, hAV, hVi⟩ := hinj'.exists_isOpen_superset hAc
    (fun x _ ↦ hfc.continuousAt) (by
      intro x hx
      obtain ⟨U, hUo, hxU, hUi⟩ := old.mZF ⟨x, hAG hx⟩
      exact ⟨U, hUo.mem_nhds hxU, hUi⟩)
  obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp (hVo.inter hW)
  have hAO : A ⊆ O := by
    intro x hx
    exact hOV.symm.subset ⟨hAV (show (⟨x, hAD hx⟩ : aqs) ∈ Subtype.val ⁻¹' A from hx), hAW hx⟩
  obtain ⟨N, hN, hAN, hNO⟩ := SimplicialComplex.a3s hA hOo hAO
  let Q := old.source
  have hQ := old.a9B
  have hQs : Q.space = aqs := old.ayU
  obtain ⟨P, hP, hPs⟩ := N.a2f Q hN hQ
  have hPD : P.space ⊆ aqs := fun _ hx ↦ hQs ▸ (hPs.subset hx).2
  have hPV (x : P.space) : (⟨x, hPD x.property⟩ : aqs) ∈ V ∩ Subtype.val ⁻¹' W :=
    hOV.subset (hNO (hPs.subset x.property).1)
  let U : Set aqs := Subtype.val ⁻¹' interior N.space
  have hUi : Subtype.val '' U ⊆ P.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPs.symm.subset ⟨interior_subset hx, hQs.symm ▸ x.property⟩
  have hPL := hf.restrict_finite P hP hPD
  let : CompactSpace P.space := isCompact_iff_compactSpace.mp (P.adC hP)
  refine ⟨P, U, hP, fun x hx ↦ ⟨hPD hx, (hPV ⟨x, hx⟩).2⟩,
    isOpen_interior.preimage continuous_subtype_val, fun x hx ↦ hAN hx, hUi, ?_, hPL⟩
  have amM : Function.Injective (fun x : P.space ↦ f x) := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : aqs → E) (hVi (hPV x).1 (hPV y).1 hxy))
  exact ((hPL.continuousOn.comp_continuous continuous_subtype_val
    (fun x ↦ x.property)).isClosedEmbedding amM).isEmbedding
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem acvQ
    {κ : Type*} [Finite κ] {H T : Set P2}
    (hH : c8 P2 H (frontier H))
    (hT : c8 P2 T (frontier T)) (hHT : H ⊆ interior T)
    (pieces : κ → Set P2)
    (hsub : ∀ i, pieces i ⊆ T \ interior H)
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (hball : ∀ i, c8 ℝ (pieces i)
      (pieces i ∩ (frontier H ∪ frontier T)))
    (a : P2) (fO : (⋃ i, pieces i) ∩ frontier H = {a})
    (aqe : ∃ i, Disjoint (pieces i) (frontier H)) :
    ∃ (i : κ) (D B U V : Set P2),
      c8 P2 D (U ∪ pieces i) ∧
      c8 P2 B (pieces i ∪ V) ∧
      c8 ℝ U (U ∩ pieces i) ∧
      D ∪ B = T ∧ D ∩ B = pieces i ∧
      D ∩ frontier T = U ∧ B ∩ frontier T = V ∧
      H ⊆ interior B ∧ Disjoint D H ∧ D ⊆ T \ H ∧
      D ∩ (⋃ j, pieces j) = pieces i := by
  classical
  have apy : Disjoint (frontier H) (frontier T) := by
    refine disjoint_left.mpr fun x hxH hxT ↦ ?_
    exact hxT.2 (hHT (hH.1 hxH))
  obtain ⟨s, b, ha, hb, _, hs, _, _, _, _, cUt⟩ :=
    neJ pieces (frontier H) (frontier T)
      a apy hdis fO (fun i ↦ Or.inl (hball i))
  let I := {i : κ // i ≠ s}
  have hI : Nonempty I := by
    obtain ⟨i, hi⟩ := aqe
    refine ⟨⟨i, ?_⟩⟩
    intro his
    exact disjoint_left.mp hi (his.symm ▸ hs.1 (Or.inl rfl)) ha
  letI : Nonempty I := hI
  have ayf (i : I) : c8 ℝ (pieces i) (pieces i ∩ frontier T) :=
    (cUt i i.property).2.1 ▸ hball i
  choose u v huv rP using fun i : I ↦ (ayf i).brT
  have dVJ (i : I) : c8 ℝ (pieces i) {u i, v i} := rP i ▸ ayf i
  have hu (i : I) : u i ∈ frontier T := ((rP i).superset (Or.inl rfl)).2
  have hv (i : I) : v i ∈ frontier T := ((rP i).superset (Or.inr rfl)).2
  have kZ (i : I) : pieces i \ {u i, v i} ⊆ interior T := by
    rw [hT.aYn rfl]
    exact fun x hx ↦ ⟨(hsub i hx.1).1, fun hq ↦ hx.2 ((rP i).subset ⟨hx.1, hq⟩)⟩
  have qMM (i : I) : Disjoint (pieces i) H := by
    refine disjoint_left.mpr fun x hx hxH ↦ ?_
    exact disjoint_left.mp (cUt i i.property).1 hx
      ⟨subset_closure hxH, (hsub i hx).2⟩
  have bY3 : Pairwise (fun i j : I ↦ Disjoint (pieces i) (pieces j)) :=
    fun i j hij ↦ hdis (fun heq ↦ hij (Subtype.ext heq))
  obtain ⟨i, D, B, U, V, hU, _, _, _, hD, hB, hcover, agh, hDU, hBV,
    dIs, hDH, hDT, kO, hspan⟩ :=
    acvR (fun i : I ↦ pieces i) u v hH hT hHT
      dVJ huv hu hv kZ qMM bY3
  have acvS : Disjoint D (pieces s) := by
    exact hspan (pieces s) hs.isConnected.isPreconnected
      (fun x hx ↦ (hsub s hx).1) (hdis i.property.symm)
      ⟨a, hs.1 (Or.inl rfl), hH.1 ha⟩
  have ajC : D ∩ (⋃ j, pieces j) = pieces i := by
    apply Subset.antisymm
    · rintro x ⟨hxD, df3⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp df3
      by_cases hjs : j = s
      · exact (disjoint_left.mp acvS hxD (hjs ▸ hxj)).elim
      · let j' : I := ⟨j, hjs⟩
        by_cases hji : j' = i
        · exact congrArg Subtype.val hji ▸ hxj
        · exact (disjoint_left.mp (kO j' hji) hxD hxj).elim
    · intro x hx
      exact ⟨(agh.superset hx).1, mem_iUnion.mpr ⟨i, hx⟩⟩
  have nfM : U ∩ pieces i = {u i, v i} := by
    apply Subset.antisymm
    · intro x hx
      exact (rP i).subset ⟨hx.2, (hDU.superset hx.1).2⟩
    · intro x hx
      exact ⟨hU.1 hx, (dVJ i).1 hx⟩
  exact ⟨i, D, B, U, V, hD, hB, nfM.symm ▸ hU, hcover, agh,
    hDU, hBV, dIs, hDH, hDT, ajC⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => Set.ofPred (fun x : P2 => depth 8 x = -1 ∨ depth 8 x = 1)
theorem acpz
    {κ α : Type*} [Finite κ] [Nonempty κ]
    (n : κ → ℕ) (P : ∀ i, Polygon P2 (n i + 3))
    (hP : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    (fq : ∀ i x, x ∈ (P i).boundary ℝ → -1 < depth 8 x ∧ depth 8 x < 1)
    (hdis : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {A : Set P2} (hA : IsPreconnected A)
    (hAP : ∀ i, Disjoint A ((P i).boundary ℝ))
    (o9 : ∃ x ∈ A, depth 8 x = -1) (hinner : ∃ x ∈ A, depth 8 x = 1)
    (arcs : α → Set P2) (hconn : ∀ a, IsPreconnected (arcs a))
    (lW : ∀ a, (arcs a ∩ Rim).Nonempty)
    (awT : ∀ a i, Disjoint (arcs a) ((P i).boundary ℝ)) :
    ∃ i, c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ⊆ {x : P2 | -1 < depth 8 x ∧ depth 8 x < 1} ∧
      Disjoint A (closure (P i).inside) ∧
      Disjoint (⋃ a, arcs a) (closure (P i).inside) ∧
      closure (P i).inside ∩ ((⋃ a, arcs a) ∪ (⋃ j, (P j).boundary ℝ)) =
        (P i).boundary ℝ ∧
      Disjoint (P i).inside ((⋃ a, arcs a) ∪ (⋃ j, (P j).boundary ℝ)) := by
  obtain ⟨i, hball, hinter, kO⟩ :=
    Polygon.iNo n P hP hPi hdis
  have lU := (rzD (P i) (hP i) (hPi i)
    (fq i) hA (hAP i) o9 hinner).2
  have es3 := acpA (P i) (hP i) (hPi i)
    (fq i) hA (hAP i) o9
  have kL : Disjoint (⋃ a, arcs a) (closure (P i).inside) := by
    apply disjoint_iUnion_left.mpr
    intro a
    apply mKJ (P i) (hP i) (hPi i) (hconn a) (awT a i)
    obtain ⟨x, hxa, aLw⟩ := lW a
    refine ⟨x, hxa, ?_⟩
    intro hxD
    have hx := lU hxD
    rcases aLw with h | h <;> linarith [hx.1, hx.2]
  refine ⟨i, hball, lU, es3, kL, ?_, ?_⟩
  · rw [inter_union_distrib_left, kL.symm.inter_eq, empty_union, hinter]
  · exact disjoint_union_right.mpr
      ⟨kL.symm.mono_left subset_closure, kO⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem j3.acuz
    {W X ι : Type*}
    [Qc W] [Qd ℝ W] [FiniteDimensional ℝ W]
    [Qb X] {e : ι → Qa X V3}
    {R S T S₀ C₀ C₁ : Set X} (he : j3 e R) (hSR : S ⊆ R) (hTR : T ⊆ R)
    (hS₀ : S₀ ⊆ frontier R)
    {d : ℝ} (hd : 0 < d) (u : P2 → X)
    (hu : e5 e u (Icc (-d) d ×ˢ Icc (-d) d))
    (hui : InjOn u (Icc (-d) d ×ˢ Icc (-d) d))
    (huS : MapsTo u (Icc (-d) d ×ˢ Icc (-d) d) S₀)
    (gej : ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ C₀ ↔ z.2 = 0)
    (gek : ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ C₁ ↔ z.1 = 0)
    {B D₀ D₁ : Set W} (HB : B ≃ₜ frontier R) {a : ℝ} (ha : 0 < a)
    (c : W × ℝ → X) (hc : e5 e c (B ×ˢ Icc (0 : ℝ) a))
    (hi : InjOn c (B ×ˢ Icc (0 : ℝ) a))
    (hbase : ∀ x : B, c (x, 0) = HB x)
    (hcR : MapsTo c (B ×ˢ Icc (0 : ℝ) a) R)
    (bJs : ∀ z ∈ B ×ˢ Icc (0 : ℝ) a, c z ∈ frontier R ↔ z.2 = 0)
    (hD₀ : D₀ ⊆ B) (hD₁ : D₁ ⊆ B)
    (ba4 : S ∩ c '' (B ×ˢ Ico (0 : ℝ) a) = c '' (D₀ ×ˢ Ico (0 : ℝ) a))
    (a5v : T ∩ c '' (B ×ˢ Ico (0 : ℝ) a) = c '' (D₁ ×ˢ Ico (0 : ℝ) a))
    (cAQ : (c '' (D₀ ×ˢ ({0} : Set ℝ))) ∩ S₀ = C₀)
    (bIb : (c '' (D₁ ×ˢ ({0} : Set ℝ))) ∩ S₀ = C₁) :
    ∃ C : aes e S T (u 0) true,
      (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    (aa2 (show -d < d by linarith)).prod
      (aa2 (show -d < d by linarith))
  obtain ⟨w, hw, hwi, hwR, hw0, chA, rAI⟩ :=
    acuA he.compatible HB (half_pos ha) (half_lt_self ha)
      c hc hi hbase hcR bJs J hJ u (hJs.symm ▸ hu)
      (hui.mono hJs.subset) (fun _ hz => hS₀ (huS (hJs.subset hz)))
  have hcenter : w 0 = u 0 := hw0 0 (hJs.symm.subset (by
    change (-d ≤ 0 ∧ 0 ≤ d) ∧ (-d ≤ 0 ∧ 0 ≤ d)
    constructor <;> constructor <;> linarith))
  have dHQ (z : P2 × ℝ) (hz : z ∈ J.space ×ˢ Icc (0 : ℝ) (a / 2)) :
      w z ∈ S ↔ z.1.2 = 0 := by
    rw [rAI S D₀ hD₀ ba4 z hz]
    have hs := huS (hJs.subset hz.1)
    have heq : u z.1 ∈ c '' (D₀ ×ˢ ({0} : Set ℝ)) ↔
        u z.1 ∈ (c '' (D₀ ×ˢ ({0} : Set ℝ))) ∩ S₀ :=
      ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
    rw [heq, cAQ]
    exact gej _ (hJs.subset hz.1)
  have b45 (z : P2 × ℝ) (hz : z ∈ J.space ×ˢ Icc (0 : ℝ) (a / 2)) :
      w z ∈ T ↔ z.1.1 = 0 := by
    rw [rAI T D₁ hD₁ a5v z hz]
    have hs := huS (hJs.subset hz.1)
    have heq : u z.1 ∈ c '' (D₁ ×ˢ ({0} : Set ℝ)) ↔
        u z.1 ∈ (c '' (D₁ ×ˢ ({0} : Set ℝ))) ∩ S₀ :=
      ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
    rw [heq, bIb]
    exact gek _ (hJs.subset hz.1)
  rw [hJs] at hw hwi hwR chA dHQ b45
  have hout := he.acuB hSR hTR
    hd (half_pos ha) w hw hwi hwR chA dHQ b45
  rwa [hcenter] at hout
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem nfi
    {X : Type*} [Qb X] (F G : X ≃ₜ X)
    {S U : Set X} (hFG : EqOn F G U) (hGU : G ⁻¹' U = U)
    {y : X} (hy : y ∈ U) : y ∈ F '' S ↔ y ∈ G '' S := by
  have hpre : G.symm y ∈ U := hGU.subset (by simpa only [mem_preimage, G.apply_symm_apply])
  have hF : F (G.symm y) = y := (hFG hpre).trans (G.apply_symm_apply y)
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hxeq : x = G.symm y := F.injective (hxy.trans hF.symm)
    exact ⟨G.symm y, hxeq ▸ hx, G.apply_symm_apply y⟩
  · rintro ⟨x, hx, hxy⟩
    have hxeq : x = G.symm y := G.injective (hxy.trans (G.apply_symm_apply y).symm)
    exact ⟨G.symm y, hxeq ▸ hx, hF⟩
theorem rAk
    {X κ : Type*} [Qb X]
    (F : X ≃ₜ X) (G : κ → X ≃ₜ X)
    {S P K : Set X} (U A W : κ → Set X)
    (hK : K ⊆ ⋃ i, A i) (hAU : ∀ i, A i ⊆ U i)
    (hfix : EqOn F id Kᶜ)
    (atp : ∀ i, EqOn (G i) id (A i)ᶜ)
    (hFG : ∀ i, EqOn F (G i) (U i))
    (hnew : ∀ i, ((G i '' S) \ S) ⊆ W i)
    (hold : S ∩ P ⊆ ⋃ i, W i) :
    (F '' S) ∩ P ⊆ ⋃ i, W i := by
  intro y hy
  by_cases hyS : y ∈ S
  · exact hold ⟨hyS, hy.2⟩
  have hyK : y ∈ K := by
    by_contra hn
    obtain ⟨x, hx, hxy⟩ := hy.1
    exact hyS ((F.injective (hxy.trans (hfix hn).symm)) ▸ hx)
  obtain ⟨i, hyA⟩ := mem_iUnion.mp (hK hyK)
  have hGU : G i ⁻¹' U i = U i :=
    (G i).injective.fwc
      (fun x hx => atp i (fun h => hx (hAU i h)))
  have hyG := (nfi F (G i) (hFG i) hGU (hAU i hyA)).mp hy.1
  exact mem_iUnion.mpr ⟨i, hnew i ⟨hyG, hyS⟩⟩
theorem acsV
    {X κ : Type*} [Qb X]
    (F : X ≃ₜ X) (G : κ → X ≃ₜ X)
    {S P V : Set X} (U A W : κ → Set X)
    (hAU : ∀ i, A i ⊆ U i) (hWU : ∀ i, W i ⊆ U i)
    (atp : ∀ i, EqOn (G i) id (A i)ᶜ)
    (hFG : ∀ i, EqOn F (G i) (U i))
    (hcover : (F '' S) ∩ P ⊆ ⋃ i, W i)
    (kO : ∀ i, Disjoint (G i '' S) (V ∩ W i)) :
    Disjoint (F '' S) (V ∩ P) := by
  apply disjoint_left.mpr
  rintro y hy ⟨hyV, hyP⟩
  obtain ⟨i, hyW⟩ := mem_iUnion.mp (hcover ⟨hy, hyP⟩)
  have hGU : G i ⁻¹' U i = U i :=
    (G i).injective.fwc
      (fun x hx => atp i (fun h => hx (hAU i h)))
  have hyG := (nfi F (G i) (hFG i) hGU (hWU i hyW)).mp hy
  exact disjoint_left.mp (kO i) hyG ⟨hyV, hyW⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
theorem rAo
    {E V X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qb X] [T2Space X]
    (Q : Qa E X) (A B : Qa V X)
    (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hK : Qf K) (hKS : K ⊆ Q.source)
    (auH : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (ayo : EqOn F id (Q '' K)ᶜ)
    (apQ : H.toOpenPartialHomeomorph ∈ jz E)
    (hAQ : k7 (A.trans Q.symm) (A.trans Q.symm).source)
    (hQB : k7 (Q.trans B.symm) (Q.trans B.symm).source)
    (hAB : A.trans B.symm ∈ jz V) :
    A.trans (F.toOpenPartialHomeomorph.trans B.symm) ∈ jz V := by
  let T := A.trans (F.toOpenPartialHomeomorph.trans B.symm)
  let D := A.trans Q.symm
  let C := Q.trans B.symm
  let G := D.trans (H.toOpenPartialHomeomorph.trans C)
  have hHS : MapsTo H Q.source Q.source := by
    intro x hx
    by_contra hn
    have cdc : H x ∉ K := fun h => hn (hKS h)
    have he : H x = x := H.injective (auH cdc)
    exact hn (he.symm ▸ hx)
  have hO : IsOpen (Q '' K)ᶜ :=
    (hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  have anu : k7 G G.source :=
    (hQB.comp ((aTW E _).mp apQ).1).comp hAQ
  have nfo := (aTW V (A.trans B.symm)).mp hAB |>.1
  apply (amL T).mpr
  apply k7.locality
  intro x hx
  by_cases hxQ : A x ∈ Q.target
  · refine ⟨D.source, ⟨hx.1, hxQ⟩, ?_⟩
    have hsub : T.source ∩ D.source ⊆ G.source := by
      intro y hy
      refine ⟨hy.2, mem_univ _, hHS (Q.map_target hy.2.2), ?_⟩
      have hval : F (A y) = Q (H (Q.symm (A y))) := hFQ hy.2.2
      change Q (H (Q.symm (A y))) ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (anu.mono (T.open_source.inter D.open_source) hsub).congr
    intro y hy
    change B.symm (Q (H (Q.symm (A y)))) = B.symm (F (A y))
    exact congrArg B.symm (hFQ hy.2.2).symm
  · have xQ : A x ∈ (Q '' K)ᶜ := by
      rintro ⟨y, hy, he⟩
      exact hxQ (he ▸ Q.map_source (hKS hy))
    let W := A.source ∩ A ⁻¹' (Q '' K)ᶜ
    have hW : IsOpen W := A.continuousOn_toFun.isOpen_inter_preimage A.open_source hO
    refine ⟨W, ⟨hx.1, xQ⟩, ?_⟩
    have hsub : T.source ∩ W ⊆ (A.trans B.symm).source := by
      intro y hy
      refine ⟨hy.1.1, ?_⟩
      have hval : F (A y) = A y := ayo hy.2.2
      change A y ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (nfo.mono (T.open_source.inter hW) hsub).congr
    intro y hy
    change B.symm (A y) = B.symm (F (A y))
    exact congrArg B.symm (ayo hy.2.2).symm
theorem actj
    {E X : Type*} [Qb E] [Qb X]
    (Q : Qa E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hKS : K ⊆ Q.source) (auH : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    {S : Set X} {P : Set E}
    (hS : ∀ z ∈ Q.source, Q z ∈ S ↔ z ∈ P) :
    ∀ z ∈ Q.source, Q z ∈ F '' S ↔ z ∈ H '' P := by
  intro z hz
  have hHz : H.symm z ∈ Q.source := by
    by_contra hn
    have cdc : H.symm z ∉ K := fun h => hn (hKS h)
    have heq : H.symm z = z := (auH cdc).symm.trans (H.apply_symm_apply z)
    exact hn (heq.symm ▸ hz)
  have rAp : F (Q (H.symm z)) = Q z := by
    have h := hFQ (Q.map_source hHz)
    change F (Q (H.symm z)) = Q (H (Q.symm (Q (H.symm z)))) at h
    rw [Q.left_inv hHz, H.apply_symm_apply] at h
    exact h
  have hmem : Q z ∈ F '' S ↔ Q (H.symm z) ∈ S := by
    constructor
    · rintro ⟨x, hx, heq⟩
      exact F.injective (heq.trans rAp.symm) ▸ hx
    · exact fun hx => ⟨_, hx, rAp⟩
  rw [hmem, hS _ hHz]
  constructor
  · exact fun h => ⟨_, h, H.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [H.symm_apply_apply] using hx
end PoincareMT.aY.bh9
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.aht
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aclj
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R U : Set X}
    (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R) (hU : IsOpen U)
    (kZ : ∀ z : D, j z ∈ U → (j z ∈ frontier R ↔ (z : V2) ∈ Q))
    (z : D) (hzU : j z ∈ U) :
    ∃ H : Qa X C3,
      j z ∈ H.source ∧ H.source ⊆ U ∧
      H.target = interior (alF.box 1) ∧ H (j z) = 0 ∧
      (∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0)) := by
  obtain ⟨_, _, _, _, _, _, oq, _⟩ :=
    arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  have hjK : e5 e j K.space := hKD.symm ▸ hj
  have e4Y : Topology.IsEmbedding (fun x : K.space => j x) :=
    hemb.comp (Homeomorph.setCongr hKD).isEmbedding
  let zK : K.space := ⟨z, hKD.symm.subset z.property⟩
  by_cases hz : (z : V2) ∈ Q
  · obtain ⟨G₀, A, hzG₀, hG₀z, hA, aclv, rxW, aclw⟩ :=
      he.gSf ((kZ z hzU).mpr hz)
    let G := G₀.restrOpen U hU
    have dXR (i : ι) : (e i).symm.trans G ∈ jz V3 :=
      (e i).blG G₀ (aclv i) hU
    obtain ⟨H, B, hzH, hHz, hB, _, hHi, gde, aRy⟩ :=
      keL hz
    have kF : ∀ x ∈ H.source, x ∈ K.space ↔ 0 ≤ B (H x) := by
      simpa only [hKD] using gde
    have mo (x : V2) (hx : x ∈ K.space) (hxG : j x ∈ G.source) :
        0 ≤ A (G (j x)) := (rxW (j x) hxG.1).mp (hDR (hKD.subset hx))
    have hzero (x : V2) (hx : x ∈ K.space) (hxH : x ∈ H.source)
        (hxG : j x ∈ G.source) : A (G (j x)) = 0 ↔ B (H x) = 0 :=
      (aclw (j x) hxG.1).symm.trans
        ((kZ ⟨x, hKD.subset hx⟩ hxG.2).trans (aRy x hxH))
    obtain ⟨C, hzC, hCG, hCt, hCz, hCA, hCS, gWE⟩ :=
      m9E K hK hjK e4Y zK H hzH hHz hHi
        B hB kF G dXR ⟨hzG₀, hzU⟩ hG₀z A hA mo hzero
    refine ⟨C, hzC, fun _ hx => (hCG hx).2, hCt, hCz, gWE, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      exact (rxW x (hCG hx).1).trans (hCA x hx)
    · simpa only [hKD] using hCS
  · have hzint : (z : V2) ∈ interior D := by
      by_contra hnot
      have cW : (z : V2) ∈ frontier D :=
        isClosed_closedBall.frontier_eq.symm.subset ⟨z.property, hnot⟩
      rw [frontier_closedBall _ one_ne_zero] at cW
      exact hz cW
    have m9F : j z ∈ interior R := by
      by_contra hnot
      exact hz ((kZ z hzU).mp
        (he.closed.frontier_eq.symm.subset ⟨hDR z.property, hnot⟩))
    obtain ⟨i, hi⟩ := he.cover (j z)
    have m9G : (zK : V2) ∈ interior K.space := by
      simpa only [hKD] using hzint
    obtain ⟨H, hzH, b6E, hHt, hHz, hHS, gdc⟩ :=
      m9H K hK hjK e4Y (e i)
        (fun a => he.compatible a i) zK m9G hi (hU.inter isOpen_interior)
        ⟨hzU, m9F⟩
    refine ⟨H, hzH, fun _ hx => (b6E hx).1.1, hHt, hHz, gdc,
      Or.inl ⟨fun _ hx => (b6E hx).1.2, ?_⟩⟩
    simpa only [hKD] using hHS
end PoincareMT.aY.dO.Annuli.aht
end
section
open Set Geometry
namespace PoincareMT.aY.arQ
local notation "V3" => (Fin 3 → ℝ)
theorem nbJ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {N F D : Set X}
    (M : arQ e N F) (hD : IsClosed D)
    (cW : Disjoint F (frontier D)) (ejK : (F \ interior D).Nonempty) :
    ∃ cde : arQ e N (F \ interior D),
      cde.complexity ≤ M.complexity ∧ cde.count ≤ M.count ∧
      ((F ∩ D).Nonempty → cde.count < M.count) := by
  classical
  by_cases nZ : (F ∩ D).Nonempty
  · obtain ⟨J, hcard, _, hnew, _⟩ :=
      Poincare.Topology.acaY M.components hD
        (fun i => (M.component i).2.1.isPreconnected)
        (fun i => cW.mono_left (M.component i).2.2.1)
        (fun i x hx => by rw [M.cover]; exact (M.component i).2.2.2 x hx)
        (M.cover.symm ▸ nZ)
    rw [M.cover] at hnew
    have hJ : J.Nonempty := by
      obtain ⟨x, hx⟩ := hnew.symm ▸ ejK
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjJ, _⟩ := mem_iUnion.mp hj
      exact ⟨j, hjJ⟩
    obtain ⟨cde, hcount, gbf⟩ := M.acaM J hJ
    have hlt : cde.count < M.count := by simpa only [hcount, Fintype.card_fin] using hcard
    exact hnew.symm ▸ ⟨cde, gbf, hlt.le, fun _ => hlt⟩
  · have hnew : F \ interior D = F := by
      apply sdiff_eq_left.mpr
      exact Set.disjoint_left.mpr (fun x hx hxD => nZ ⟨x, hx, interior_subset hxD⟩)
    rw [hnew]
    exact ⟨M, le_rfl, le_rfl, fun h => (nZ h).elim⟩
end PoincareMT.aY.arQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "D3" => closedBall (0 : V3) 1
local notation "Q3" => sphere (0 : V3) 1
theorem kg8 {a b : ℝ} (hab : a < b) :
    ∃ h : Q3 ≃ₜ aWM a b, h.f8 := by
  let c : E ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  have hball := iXO hab
  obtain ⟨H, hH, fq⟩ := hball.aXz c
  have yQ (x : D3) : (x : V3) ∈ Q3 ↔
      (H.symm x : E) ∈ aWM a b := by
    have h := fq (H.symm x)
    rw [H.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
    exact h.symm
  obtain ⟨J, hJ, hJQ⟩ := a2d (ι := Fin 3)
  exact ⟨H.symm.aqz sphere_subset_closedBall hball.1 yQ,
    hH.symm.aqz sphere_subset_closedBall hball.1 yQ J hJ hJQ⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.adW
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X (Fin 3 → ℝ)} {D S : Set X}
theorem dYb (b : adW e D S) :
    Nonempty (oG e S) := by
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  exact ⟨{
    parametrization := b.parametrization.aqz sphere_subset_closedBall
      b.aoY (fun x => (b.aBy x).symm)
    map := b.map
    map_eq := fun x => b.map_eq ⟨x, sphere_subset_closedBall x.property⟩
    afd := hKs ▸ b.afd.restrict_finite K hK
      (hKs.subset.trans sphere_subset_closedBall)
  }⟩
end PoincareMT.aY.adW
end
section
set_option maxHeartbeats 500000
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open Classical
theorem acBF
    {E : Type*} [Qc E] [Qd ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (S : Set K.vertices) :
    K.bez S =
      ⋃ (p : K.vertices) (_ : p ∈ S) (q : K.vertices) (_ : q ∈ Sᶜ),
        (K.m6 {p.val}).space ∩
          (K.m6 {q.val}).space := by
  ext x
  simp only [Geometry.SimplicialComplex.bez,
    Geometry.SimplicialComplex.aH1, mem_inter_iff, mem_iUnion,
    exists_prop]
  tauto
noncomputable def ks2
    {V : Type*} [Fintype V] [Qi V]
    (A : AbstractSimplicialComplex V)
    (P : SimpleGraph V)
    (D : SimpleGraph (Triangle A.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq A.toPreAbstractSimplicialComplex P) :
    D.bHc ↪g
      (ayq A.toPreAbstractSimplicialComplex P).bHc where
  toFun := Sum.elim Sum.inl (fun e =>
    Sum.inr ⟨e.val, SimpleGraph.edgeSet_mono hD e.property⟩)
  inj' := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · apply congrArg (fun z : Triangle A.toPreAbstractSimplicialComplex => Sum.inl z)
      exact Sum.inl.inj h
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      cases h
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      cases h
    · change Sum.inr (⟨x.val, _⟩ :
          (ayq A.toPreAbstractSimplicialComplex P).edgeSet) =
        Sum.inr ⟨y.val, _⟩ at h
      have h' : (⟨x.val, _⟩ :
          (ayq A.toPreAbstractSimplicialComplex P).edgeSet) =
          ⟨y.val, _⟩ := @Sum.inr.inj _ _ _ _ h
      have hxy : x.val = y.val := congrArg
        (fun z : (ayq A.toPreAbstractSimplicialComplex P).edgeSet =>
          z.val) h'
      exact congrArg (fun z : D.edgeSet => Sum.inr z)
        (Subtype.ext hxy)
  map_rel_iff' := by
    intro x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [SimpleGraph.bHc, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq, true_and, false_and, and_false]
    · rfl
    · rfl
    · rfl
    · rfl
theorem rCO
    {E : Type*} [Qc E] [Qd ℝ E]
    {K : SimplicialComplex ℝ E} [Fintype K.faces]
    {S : Set K.vertices} {p q : K.vertices}
    (hp : p ∈ S) (hq : q ∈ Sᶜ) :
    (K.m6 {p.val, q.val}).space ⊆
      K.bez S := by
  rw [acBF K S]
  intro x hx
  exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, mem_iUnion.mpr ⟨q,
    mem_iUnion.mpr ⟨hq, by
      rw [K.bYL]
      exact hx⟩⟩⟩⟩
end PoincareMT.aY
end
section
open Set Topology PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.aqa
variable (p : ℝ) [Fact (0 < p)]
private def ks4 : Icc (0 : ℝ) p := ⟨0, le_rfl, le_of_lt (Fact.out : (0 : ℝ) < p)⟩
private def ks5 : Icc (0 : ℝ) p := ⟨p, le_of_lt (Fact.out : (0 : ℝ) < p), le_rfl⟩
def ag3 (i : Fin 2) (b : Bool) (t : Icc (0 : ℝ) p) : Square p :=
  if i = 0 then
    if b then (t, ks5 p) else (t, ks4 p)
  else
    if b then (ks5 p, t) else (ks4 p, t)
theorem rCQ (i : Fin 2) (t : Icc (0 : ℝ) p) :
    dvv p (ag3 p i false t) (ag3 p i true t) := by
  by_cases hi : i = 0
  · subst i
    simp [ag3, dvv, ks4, ks5]
  · have hi' : i = 1 := by
      apply Fin.eq_of_val_eq
      omega
    subst i
    simp [ag3, dvv, ks4, ks5]
theorem rCR (i : Fin 2) (b : Bool)
    (t : Icc (0 : ℝ) p) :
    projection p (ag3 p i b t) =
      projection p (ag3 p i (!b) t) := by
  cases b
  · exact nde p (rCQ p i t)
  · exact (nde p (rCQ p i t)).symm
end PoincareMT.aY.aqa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry wZ unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
noncomputable def aU1 : C(Circle, Ann) :=
  ⟨fun z => axd (⟨1 / 2, by norm_num⟩, z),
    axd.continuous.comp (continuous_const.prodMk continuous_id)⟩
theorem gSM (z : Circle) :
    (aU1 z : P2) = aen 8 (by norm_num) (z, 0) := by
  rw [aU1, ContinuousMap.coe_mk, cWT]
  change aen 8 (by norm_num) (z, 2 * (1 / 2 : ℝ) - 1) = _
  norm_num
theorem ruI
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (gamma : C(Q2, E)) (hinj : Function.Injective gamma)
    (f : V2 → E) (hf : fF f Q2)
    (hvalue : ∀ x : Q2, f x = gamma x) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), P.vH ∧
      Function.Injective P ∧ P.boundary ℝ = range gamma := by
  have hfi : InjOn f Q2 := by
    intro x hx y hy hxy
    have heq : gamma ⟨x, hx⟩ = gamma ⟨y, hy⟩ :=
      (hvalue ⟨x, hx⟩).symm.trans (hxy.trans (hvalue ⟨y, hy⟩))
    exact congrArg Subtype.val (hinj heq)
  obtain ⟨n, P, hPi, hP, hPb⟩ := aK2.brO
    a7i fvl hf
    (by rw [bD9])
    (by simpa only [bD9] using hfi)
  rw [bD9] at hPb
  refine ⟨n, P, hP, hPi, hPb.trans ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (hvalue ⟨x, hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, hvalue x⟩
noncomputable def kqK :
    (⟨ab3 false, b3t false⟩ :
      C(Circle, Ann)).Homotopy aU1 where
  toFun z := axd
    (⟨(z.1 : ℝ) / 2, by constructor <;> linarith [z.1.property.1, z.1.property.2]⟩, z.2)
  continuous_toFun := axd.continuous.comp
    ((Continuous.subtype_mk (by fun_prop)
      (fun z => by constructor <;> linarith [z.1.property.1, z.1.property.2])).prodMk
        continuous_snd)
  map_zero_left z := by
    change axd (⟨(0 : ℝ) / 2, _⟩, z) = ab3 false z
    exact (congrArg (fun t : I => axd (t, z))
      (show (⟨(0 : ℝ) / 2, _⟩ : I) = 0 from Subtype.ext (by norm_num))).trans
      (dtM z)
  map_one_left z := rfl
theorem accM
    (gamma : C(Q2, Ann)) (hinj : Function.Injective gamma)
    (f : V2 → P2) (hf : fF f Q2)
    (hvalue : ∀ x : Q2, f x = (gamma x : P2))
    (ahb : ∀ x : Q2, -1 < depth 8 (gamma x : P2) ∧ depth 8 (gamma x : P2) < 1)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1) :
    ∃ q : Q2 ≃ₜ Circle,
      Nonempty (gamma.Homotopy
        (aU1.comp ⟨q, q.continuous⟩)) := by
  let ambient : C(Q2, P2) := ⟨fun x => gamma x, continuous_subtype_val.comp gamma.continuous⟩
  have hai : Function.Injective ambient := by
    intro x y h
    exact hinj (Subtype.ext h)
  obtain ⟨n, P, hP, hi, hPb⟩ :=
    ruI ambient hai f hf hvalue
  have fq : ∀ p ∈ P.boundary ℝ, -1 < depth 8 p ∧ depth 8 p < 1 := by
    intro p hp
    obtain ⟨x, rfl⟩ := hPb.subset hp
    exact ahb x
  have kN : ∀ x, (gamma x : P2) ∈ P.boundary ℝ := fun x =>
    hPb.symm.subset (mem_range_self x)
  let J : Circle ≃ₜ Q2 :=
    (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (2 : ℝ))
      (by norm_num) (by norm_num)).trans afP.av8
  let j : C(Circle, Ann) := gamma.comp ⟨J, J.continuous⟩
  have hji : Function.Injective j := hinj.comp J.injective
  have hj : range (fun z => (j z : P2)) = P.boundary ℝ := by
    rw [hPb]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨J z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨J.symm z, by simp only [j, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, J.apply_symm_apply]; rfl⟩
  obtain ⟨q, ⟨H⟩⟩ := accN P hP hi fq
    gamma kN anv j hji hj
  let accO : (⟨fun z => ab3 false (q z),
      (b3t false).comp q.continuous⟩ : C(Circle, Ann)).Homotopy
      (aU1.comp ⟨q, q.continuous⟩) := {
    toFun := fun z => kqK (z.1, q z.2)
    continuous_toFun := kqK.continuous.comp
      (continuous_fst.prodMk (q.continuous.comp continuous_snd))
    map_zero_left := fun z => kqK.apply_zero (q z)
    map_one_left := fun z => kqK.apply_one (q z) }
  let G := H.trans accO
  refine ⟨J.symm.trans q, ⟨{
    toFun := fun z => G (z.1, J.symm z.2)
    continuous_toFun := G.continuous.comp
      (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := fun z => G.apply_one (J.symm z)
  }⟩⟩
  intro z
  rw [G.apply_zero]
  exact congrArg gamma (J.apply_symm_apply z)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Q2" => sphere (0 : V2) 1
theorem acc2
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X}
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (hdis : Disjoint (F false) (F true))
    (j : Bool → (V1 × V2) → X)
    (hj : ∀ b, e5 e (j b) source)
    (hji : ∀ b, IsEmbedding (fun x : source => j b x))
    (hjR : ∀ b, MapsTo (j b) source R)
    (kZ : ∀ b (x : source), j b x ∈ frontier R ↔
      (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (hmark : ∀ b c (z : Q2), j b (endpoint c, z) ∈ F c)
    (p : X) (hpoint : (j false '' source ∩ j true '' source) ∩ F false = {p}) :
    ∃ g : Bool → (ℝ × ℝ) → X,
      (∀ b, e5 e (g b) Ann) ∧
      (∀ b, InjOn (g b) Ann) ∧
      (∀ b, MapsTo (g b) Ann R) ∧
      (∀ b (x : Ann), g b x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b (x : Ann), g b x ∈ F false ↔ depth 8 x = -1) ∧
      (∀ b (x : Ann), depth 8 x = 1 → g b x ∈ F true) ∧
      (∀ b, g b '' Ann = j b '' source) ∧
      (g false '' Ann ∩ g true '' Ann) ∩ F false = {p} := by
  obtain ⟨K, _, hKs⟩ := dIE
  have z4 (b : Bool) := ruL
    (F := F) K hKs (hKs.symm ▸ hj b)
    ((hji b).comp (Homeomorph.setCongr hKs).isEmbedding)
    (fun x hx => hjR b (hKs.subset hx))
    (fun x => kZ b ⟨x, hKs.subset x.property⟩) (hmark b)
  choose period H g hH hHi hvalue lW hg hgi hgR hgp hgm himage using z4
  have himage (b : Bool) : g b '' Ann = j b '' source := by
    simpa only [hKs] using himage b
  have hlast (b : Bool) (x : Ann) (hx : depth 8 x = 1) : g b x ∈ F true := by
    have hm : x ∈ range (ab3 true) := by
      rw [beC]
      exact hx
    obtain ⟨z, rfl⟩ := hm
    exact hgm b true z
  refine ⟨g, hg, ?_, hgR, hgp, ?_, hlast, himage, ?_⟩
  · intro b x hx y hy hxy
    exact congrArg Subtype.val ((hgi b).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  · intro b x
    constructor
    · intro hx
      rcases (hgp b x).mp (hF false hx) with hd | hd
      · exact hd
      · exact (disjoint_left.mp hdis hx (hlast b x hd)).elim
    · intro hx
      have hm : x ∈ range (ab3 false) := by
        rw [beC]
        exact hx
      obtain ⟨z, rfl⟩ := hm
      exact hgm b false z
  · rw [himage false, himage true]
    exact hpoint
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => unitInterval
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Rect" => rectangle (4 * (8 : ℝ)) 1
private noncomputable def i1I : Rect ≃ₜ (I × I) where
  toFun x := (⟨((x : P2).2 + 1) / 2, by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩,
    ⟨(x : P2).1 / 32, by constructor <;> linarith [x.property.1.1, x.property.1.2]⟩)
  invFun x := ⟨(32 * (x.2 : ℝ), 2 * (x.1 : ℝ) - 1),
    ⟨by constructor <;> linarith [x.2.property.1, x.2.property.2],
     by constructor <;> linarith [x.1.property.1, x.1.property.2]⟩⟩
  left_inv x := by apply Subtype.ext; ext <;> dsimp <;> ring
  right_inv x := by apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private noncomputable def gdO : C(Rect, Ann) :=
  ⟨fun x => axd
    ((i1I x).1,
      ((32 * ((i1I x).2 : ℝ) : ℝ) : Circle)), by fun_prop⟩
private theorem gYL (x : Rect) :
    (gdO x : P2) = aRz 8 x := by
  rw [show gdO x = axd
    ((i1I x).1,
      ((32 * ((i1I x).2 : ℝ) : ℝ) : Circle)) from rfl,
    cWT]
  change aen 8 (by norm_num)
    (((32 * ((x : P2).1 / 32) : ℝ) : Circle), 2 * (((x : P2).2 + 1) / 2) - 1) = _
  rw [show 32 * ((x : P2).1 / 32) = (x : P2).1 by ring,
    show 2 * (((x : P2).2 + 1) / 2) - 1 = (x : P2).2 by ring]
  exact bBr (by norm_num)
    (by have hh := abs_le.mpr x.property.2; linarith) x.property.1
theorem aceW
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (apy : ∀ side z, G (ab3 side z) = ab3 side z)
    (j8 : ∀ t : I, G (axd (t, 0)) =
      axd (t, 0)) :
    ∃ e : Rect ≃ₜ Rect, e.f8 ∧
      (∀ x : Rect, (x : P2) ∈ frontier Rect → e x = x) ∧
      ∀ x : Rect, aRz 8 (e x) =
        (G ⟨aRz 8 x, (gYL x) ▸
          (gdO x).property⟩ : P2) := by
  classical
  let C := axd
  let g := C.trans (G.trans C.symm)
  have hg0 (z : Circle) : g (0, z) = (0, z) := by
    change C.symm (G (axd (0, z))) = _
    rw [dtM, apy, ← dtM]
    exact C.symm_apply_apply _
  have hg1 (z : Circle) : g (1, z) = (1, z) := by
    change C.symm (G (axd (1, z))) = _
    rw [dJ6, apy, ← dJ6]
    exact C.symm_apply_apply _
  have hgc (t : I) : g (t, 0) = (t, 0) := by
    change C.symm (G (axd (t, 0))) = _
    rw [j8]
    exact C.symm_apply_apply _
  obtain ⟨f, hf, hfix⟩ := aceX g hg0 hg1 hgc
  let A := i1I
  let e : Rect ≃ₜ Rect := A.trans (f.trans A.symm)
  have aAt (x : Rect) : gdO (e x) = G (gdO x) := by
    change C ((A (A.symm (f (A x)))).1,
      ((32 * ((A (A.symm (f (A x)))).2 : ℝ) : ℝ) : Circle)) = _
    rw [A.apply_symm_apply, hf]
    change C (C.symm (G (gdO x))) = _
    exact C.apply_symm_apply _
  have a4o (x : Rect) (hx : (x : P2) ∈ frontier Rect) : e x = x := by
    have hx' : (x : P2).1 = 0 ∨ (x : P2).1 = 4 * 8 ∨
        (x : P2).2 = -1 ∨ (x : P2).2 = 1 := by
      change (x : P2) ∈ frontier (Icc (0 : ℝ) (4 * 8) ×ˢ Icc (-1 : ℝ) 1) at hx
      rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
        frontier_Icc (by norm_num : (0 : ℝ) ≤ 4 * 8),
        frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simpa only [or_assoc] using
        (show ((x : P2).1 = 0 ∨ (x : P2).1 = 4 * 8) ∨
          ((x : P2).2 = -1 ∨ (x : P2).2 = 1) from
          hx.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
    have n8 : (A x).1 = 0 ∨ (A x).1 = 1 ∨ (A x).2 = 0 ∨ (A x).2 = 1 := by
      rcases hx' with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by change (x : P2).1 / 32 = 0; rw [h]; norm_num))))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by change (x : P2).1 / 32 = 1; rw [h]; norm_num))))
      · exact Or.inl (Subtype.ext (by change ((x : P2).2 + 1) / 2 = 0; rw [h]; norm_num))
      · exact Or.inr (Or.inl (Subtype.ext (by change ((x : P2).2 + 1) / 2 = 1; rw [h]; norm_num)))
    change A.symm (f (A x)) = x
    rw [hfix _ n8, A.symm_apply_apply]
  let r : P2 → P2 := fun x => if hx : x ∈ Rect then e ⟨x, hx⟩ else 0
  have hr (x : Rect) : r x = (e x : P2) := by simp [r, x.property]
  have hw := cpr
    (L := (8 : ℝ)) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKs, _⟩ := hw
  have hcont : Qg r K.space := by
    rw [hKs]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp e.continuous).congr fun x => (hr x).symm)
  have aYp : fF r Rect := by
    rw [← hKs]
    apply rvz (L := 8) (d := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) K hK hcont
    · intro x hx
      rw [hr ⟨x, hKs.subset hx⟩]
      have hh := (e ⟨x, hKs.subset hx⟩).property.2
      constructor <;> linarith [hh.1, hh.2]
    · obtain ⟨v, hv, hgv⟩ := hG
      have hcomp := hv.comp (cpr
        (L := (8 : ℝ)) (d := 1) (by norm_num) (by norm_num))
        (show MapsTo (aRz 8) Rect Ann from fun x hx =>
          (gYL ⟨x, hx⟩) ▸ (gdO ⟨x, hx⟩).property)
      apply (hKs.symm ▸ hcomp).congr
      intro x hx
      let y : Rect := ⟨x, hKs.subset hx⟩
      change v (aRz 8 x) = _
      rw [← gYL y, ← hgv, ← aAt, gYL]
      change aRz 8 (e y) = aen 8 (by norm_num)
        (((r y).1 : Circle), (r y).2)
      rw [hr y]
      exact (bBr (by norm_num)
        (by
          change 4 * |(e y : P2).2| < 8
          have hh := abs_le.mpr (e y).property.2
          linarith) (e y).property.1).symm
  refine ⟨e, ⟨r, aYp, fun x => (hr x).symm⟩, a4o, ?_⟩
  intro x
  have h := congrArg Subtype.val (aAt x)
  rw [gYL] at h
  exact h.trans (congrArg (fun y : Ann => (G y : P2))
    (Subtype.ext (gYL x)))
theorem aceY
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (apy : ∀ side z, G (ab3 side z) = ab3 side z)
    (j8 : ∀ t : I, G (axd (t, 0)) =
      axd (t, 0)) :
    ∃ (A : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      A 0 = Homeomorph.refl Ann ∧ A 1 = G ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F (t, x) = (A t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi (t, x) = ((A t).symm x : P2)) ∧
      Qe (fun p : I × Ann => A p.1 p.2) ∧
      Qe (fun p : I × Ann => (A p.1).symm p.2) ∧
      ∀ (t : I) (side : Bool) z,
        A t (ab3 side z) = ab3 side z := by
  obtain ⟨e, he, hfix, hq⟩ := aceW G hG apy j8
  obtain ⟨A, F, Fi, hzero, hF, hFi, hFv, b3O, hc, hci, hr, j6⟩ :=
    aceZ e he hfix
  refine ⟨A, F, Fi, hzero, ?_, hF, hFi, hFv, b3O, hc, hci, hr⟩
  apply Homeomorph.ext
  intro x
  obtain ⟨s, hs, hxs⟩ := a4R
    (L := 8) (d := 1) (by norm_num) (by norm_num) x
  let u : Icc (-1 : ℝ) 1 := ⟨depth 8 x, arO.mp x.property⟩
  let p : Rect := ⟨(s, u), hs, u.property⟩
  have hp : aRz 8 p = (x : P2) := by
    rw [← bBr (by norm_num)
      (show 4 * |(u : ℝ)| < 8 by have hh := abs_le.mpr u.property; linarith) hs]
    exact hxs.symm
  have harg : (⟨aen 8 (by norm_num) ((s : Circle), u),
      _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : Ann) = x :=
    Subtype.ext                        hxs.symm
  have h := j6 s hs u
  rw [harg] at h
  have htarget : aen 8 (by norm_num)
      (((e p : P2).1 : Circle), (e p : P2).2) = aRz 8 (e p) :=
    bBr (by norm_num)
      (by have hh := abs_le.mpr (e p).property.2; linarith) (e p).property.1
  apply Subtype.ext
  exact h.trans (htarget.trans ((hq p).trans
    (congrArg (fun y : Ann => (G y : P2)) (Subtype.ext hp))))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
private theorem gYO (A : ℝ →ᴬ[ℝ] ℝ) (x : ℝ) :
    A x = x * (A 1 - A 0) + A 0 := by
  have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 x
  simpa [AffineMap.lineMap_apply_ring'] using h
theorem acgk {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) :
    ∃ (c : ℝ) (n : ℕ) (t : Fin (n + 4) → ℝ),
      c ∈ Ioo (0 : ℝ) 32 ∧ Qh t ∧ t 0 = 0 ∧
      t (Fin.last (n + 3)) = 1 ∧
      (∀ i : Fin (n + 3), ∃ A : ℝ →ᴬ[ℝ] ℝ,
        EqOn f A (Icc (t i.castSucc) (t i.succ))) ∧
      ∀ (i : Fin (n + 4)) (k : ℤ), f (t i) ≠ c + 32 * (k : ℝ) := by
  obtain ⟨n, t, ht, ht0, ht1, hA⟩ := hf.mQA
  let : Fact ((0 : ℝ) < 32) := ⟨by norm_num⟩
  obtain ⟨c, hc, hcZ⟩ := AddCircle.nc2
    (32 : ℝ) (finite_range (fun i => (f (t i) : AddCircle (32 : ℝ))))
    (a := 0) (b := 32) le_rfl (by norm_num) le_rfl
  refine ⟨c, n, t, hc, ht, ht0, ht1, hA, ?_⟩
  intro i k heq
  apply hcZ
  refine ⟨i, ?_⟩
  change (f (t i) : AddCircle (32 : ℝ)) = (c : AddCircle (32 : ℝ))
  rw [heq, AddCircle.coe_add]
  have hz : ((32 * (k : ℝ) : ℝ) : AddCircle (32 : ℝ)) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  rw [hz, add_zero]
theorem acgl {f : ℝ → ℝ} {n : ℕ}
    {t : Fin (n + 4) → ℝ} (ht : Qh t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (n + 3)) = 1)
    (hA : ∀ i : Fin (n + 3), ∃ A : ℝ →ᴬ[ℝ] ℝ,
      EqOn f A (Icc (t i.castSucc) (t i.succ)))
    {c x : ℝ} (hc : ∀ i, f (t i) ≠ c) (hx : x ∈ Icc (0 : ℝ) 1)
    (hfx : f x = c) :
    ∃ (i : Fin (n + 3)) (m : ℝ), x ∈ Ioo (t i.castSucc) (t i.succ) ∧
      m ≠ 0 ∧ ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - c = m * (y - x) := by
  have hx' : x ∈ Icc (t 0) (t (Fin.last (n + 3))) := by simpa [ht0, ht1] using hx
  obtain ⟨i, hi⟩ := ht.monotone.bpv hx'
  obtain ⟨A, hAf⟩ := hA i
  have hleft : t i.castSucc < x := lt_of_le_of_ne hi.1 (fun heq => hc _ (heq ▸ hfx))
  have hright : x < t i.succ := lt_of_le_of_ne hi.2 (fun heq => hc _ (heq ▸ hfx))
  have hm : A 1 - A 0 ≠ 0 := by
    intro hz
    apply hc i.castSucc
    rw [hAf ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩, gYO, hz,
      mul_zero, zero_add]
    have hh := (hAf hi).symm.trans hfx
    rw [gYO, hz, mul_zero, zero_add] at hh
    exact hh
  refine ⟨i, A 1 - A 0, ⟨hleft, hright⟩, hm, ?_⟩
  intro y hy
  have hh := (hAf hi).symm.trans hfx
  rw [gYO] at hh
  rw [hAf hy, gYO]
  nlinarith
theorem acgm {f : ℝ → ℝ} {n : ℕ}
    {t : Fin (n + 4) → ℝ} (ht : Qh t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (n + 3)) = 1)
    (hA : ∀ i : Fin (n + 3), ∃ A : ℝ →ᴬ[ℝ] ℝ,
      EqOn f A (Icc (t i.castSucc) (t i.succ)))
    {c : ℝ} (hc : ∀ i, f (t i) ≠ c) :
    {x ∈ Icc (0 : ℝ) 1 | f x = c}.Finite := by
  classical
  choose A hAf using hA
  apply (finite_range fun i => (c - A i 0) / (A i 1 - A i 0)).subset
  rintro x ⟨hx, hfx⟩
  have hx' : x ∈ Icc (t 0) (t (Fin.last (n + 3))) := by simpa [ht0, ht1] using hx
  obtain ⟨i, hi⟩ := ht.monotone.bpv hx'
  have hh := (hAf i hi).symm.trans hfx
  rw [gYO] at hh
  have hm : A i 1 - A i 0 ≠ 0 := by
    intro hz
    apply hc i.castSucc
    rw [hAf i ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩, gYO, hz,
      mul_zero, zero_add]
    simpa [hz] using hh
  exact ⟨i, (div_eq_iff hm).mpr (by nlinarith)⟩
theorem acgj {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) :
    ∃ c ∈ Ioo (0 : ℝ) 32,
      {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, f x = c + 32 * (k : ℝ)}.Finite ∧
      ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → f x = c + 32 * (k : ℝ) →
        ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
          ∀ y ∈ Icc a b, f y - (c + 32 * (k : ℝ)) = m * (y - x) := by
  obtain ⟨c, n, t, hc, ht, ht0, ht1, hA, kO⟩ :=
    acgk hf
  have hconst (z : ℝ) : fF (fun _ : ℝ => z) (Icc 0 1) :=
    hf.postcomp (ContinuousAffineMap.const ℝ ℝ z)
  have hr : fF (fun x => (f x - c, (0 : ℝ))) (Icc 0 1) :=
    (hf.sub (hconst c)).prod_mk (hconst 0)
  have hK := acgn hr
  have oW (k : ℤ) := acgm ht ht0 ht1 hA
    (fun i => kO i k)
  refine ⟨c, hc, ?_, ?_⟩
  · apply (hK.biUnion (fun k _ => oW k)).subset
    rintro x ⟨hx, k, hk⟩
    exact mem_iUnion₂.mpr ⟨k, ⟨x, hx, by dsimp; linarith⟩, hx, hk⟩
  · intro x k hx hk
    obtain ⟨i, m, hi, hm, oA⟩ :=
      acgl ht ht0 ht1 hA (fun i => kO i k) hx hk
    refine ⟨t i.castSucc, t i.succ, m, ?_, hi.1, hi.2, ?_, hm, oA⟩
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem ruZ
    {f : ℝ → ℝ} {u v c δ : ℝ} (huv : u < v) (hδ : 0 < δ)
    (mo : ∀ x ∈ Ioo u v, c < f x)
    (hleft : ∃ a b m : ℝ, 0 ≤ a ∧ a < u ∧ u < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, f x - c = m * (x - u))
    (hright : ∃ a b m : ℝ, 0 ≤ a ∧ a < v ∧ v < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, f x - c = m * (x - v)) :
    ∃ ε l r : ℝ, 0 < ε ∧ ε < δ ∧ 0 < l ∧ l < u ∧ v < r ∧ r < 1 ∧
      f l = c - ε ∧ f r = c - ε ∧
      (∀ x ∈ Ioo l r, c - ε < f x) ∧
      (∀ x ∈ Ico l u, f x < c) ∧ (∀ x ∈ Ioc v r, f x < c) ∧
      u - l < δ ∧ r - v < δ := by
  obtain ⟨a₀, b₀, m₀, ha₀, hau, hub, hb₀, hm₀, hf₀⟩ := hleft
  obtain ⟨a₁, b₁, m₁, ha₁, hav, hvb, hb₁, hm₁, hf₁⟩ := hright
  have gYG : 0 < m₀ := by
    obtain ⟨x, hux, hx⟩ := exists_between (lt_min hub huv)
    have hp := mo x ⟨hux, (lt_min_iff.mp hx).2⟩
    have he := hf₀ x ⟨hau.le.trans hux.le, (lt_min_iff.mp hx).1.le⟩
    nlinarith
  have kqO : m₁ < 0 := by
    obtain ⟨x, hx, hxv⟩ := exists_between (max_lt hav huv)
    have hp := mo x ⟨(max_lt_iff.mp hx).2, hxv⟩
    have he := hf₁ x ⟨(max_lt_iff.mp hx).1.le, hxv.le.trans hvb.le⟩
    nlinarith
  have oQ : 0 < min δ (min (m₀ * min (u - a₀) δ) ((-m₁) * min (b₁ - v) δ)) :=
    lt_min hδ (lt_min (mul_pos gYG (lt_min (sub_pos.mpr hau) hδ))
      (mul_pos (neg_pos.mpr kqO) (lt_min (sub_pos.mpr hvb) hδ)))
  obtain ⟨ε, hε, au7⟩ := exists_between oQ
  have hεδ : ε < δ := (lt_min_iff.mp au7).1
  have ru0 := (lt_min_iff.mp (lt_min_iff.mp au7).2).1
  have ru1 := (lt_min_iff.mp (lt_min_iff.mp au7).2).2
  have hεL : ε < m₀ * (u - a₀) := ru0.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) gYG.le)
  have hεR : ε < (-m₁) * (b₁ - v) := ru1.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (neg_pos.mpr kqO).le)
  have hεLδ : ε < m₀ * δ := ru0.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) gYG.le)
  have hεRδ : ε < (-m₁) * δ := ru1.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (neg_pos.mpr kqO).le)
  let l := u - ε / m₀
  let r := v + ε / (-m₁)
  have kqP : a₀ < l := by
    have hh : ε / m₀ < u - a₀ := (div_lt_iff₀ gYG).mpr (by nlinarith)
    dsimp [l]
    linarith
  have hlu : l < u := by dsimp [l]; exact sub_lt_self _ (div_pos hε gYG)
  have hvr : v < r := by dsimp [r]; exact lt_add_of_pos_right _ (div_pos hε (by linarith))
  have cfw : r < b₁ := by
    have hh : ε / (-m₁) < b₁ - v := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    dsimp [r]
    linarith
  have bfw : m₀ * (l - u) = -ε := by dsimp [l]; field_simp; ring
  have aDn : m₁ * (r - v) = -ε := by dsimp [r]; field_simp; ring
  have hfl : f l = c - ε := by
    have hh := hf₀ l ⟨kqP.le, hlu.le.trans hub.le⟩
    rw [bfw] at hh
    linarith
  have hfr : f r = c - ε := by
    have hh := hf₁ r ⟨hav.le.trans hvr.le, cfw.le⟩
    rw [aDn] at hh
    linarith
  refine ⟨ε, l, r, hε, hεδ, ha₀.trans_lt kqP, hlu, hvr,
    cfw.trans_le hb₁, hfl, hfr, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxu : x ≤ u
    · have he := hf₀ x ⟨kqP.le.trans hx.1.le, hxu.trans hub.le⟩
      nlinarith [hx.1]
    · by_cases hvx : v ≤ x
      · have he := hf₁ x ⟨hav.le.trans hvx, hx.2.le.trans cfw.le⟩
        nlinarith [hx.2]
      · exact (sub_lt_self c hε).trans (mo x ⟨lt_of_not_ge hxu, lt_of_not_ge hvx⟩)
  · intro x hx
    have he := hf₀ x ⟨kqP.le.trans hx.1, hx.2.le.trans hub.le⟩
    nlinarith [hx.2]
  · intro x hx
    have he := hf₁ x ⟨hav.le.trans hx.1.le, hx.2.trans cfw.le⟩
    nlinarith [hx.1]
  · have hh := (div_lt_iff₀ gYG).mpr (by nlinarith : ε < δ * m₀)
    dsimp [l]
    linarith
  · have hh := (div_lt_iff₀ (neg_pos.mpr kqO)).mpr
      (by nlinarith : ε < δ * (-m₁))
    dsimp [r]
    linarith
end PoincareMT.aY.dO
end
section
open Set
namespace amA
variable {X : Type*} [Qb X]
structure cMM (S : Set X) where
  neighborhood : Set X
  positive : Set X
  negative : Set X
  iVV : IsOpen neighborhood
  base_subset : S ⊆ neighborhood
  union_eq : positive ∪ negative = neighborhood
  inter_eq : positive ∩ negative = S
  gWf : IsClosed ((Subtype.val : neighborhood → X) ⁻¹' positive)
  gWg : IsClosed ((Subtype.val : neighborhood → X) ⁻¹' negative)
  dhw : Set positive
  eiK : Set negative
  dZI : IsOpen dhw
  eDS : IsOpen eiK
  dZH : (S × Ico (0 : ℝ) 1) ≃ₜ dhw
  fwD : (S × Ico (0 : ℝ) 1) ≃ₜ eiK
  fwC : ∀ s, ((dZH (aeM s) : positive) : X) = (s : X)
  gWe : ∀ s, ((fwD (aeM s) : negative) : X) = (s : X)
end amA
namespace amA
variable {X P : Type*} [MetricSpace X] [Qb P]
theorem mZ0 {S : Set X} (hS : Qf S) [Nonempty S]
    (E : S → Qa X (P × ℝ))
    (hcover : ∀ x : S, (x : X) ∈ (E x).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (acP : ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E j y).2) V) :
    Nonempty (cMM S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨W, Rp, Rm, hW, hSW, hu, hi, hpc, hmc, hlocal⟩ :=
    qN5 hS E hcover hpair acP
  have hp : S ⊆ Rp := by
    rw [← hi]
    exact inter_subset_left
  have hm : S ⊆ Rm := by
    rw [← hi]
    exact inter_subset_right
  obtain ⟨hlp, hlm⟩ := abri hp hm E hpair (by
    intro x
    obtain ⟨i, V, hV, hxV, hVE, _, kH⟩ := hlocal x
    exact ⟨i, V, hV, hxV, hVE, kH⟩)
  have bMK : Function.Injective (Set.inclusion hp) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Rp => (z : X)) h)
  have m0c : Function.Injective (Set.inclusion hm) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Rm => (z : X)) h)
  obtain ⟨Cp, hCp, _, cp, hcp⟩ :=
    e3L (Set.inclusion hp) bMK hlp
  obtain ⟨Cm, hCm, _, cm, hcm⟩ :=
    e3L (Set.inclusion hm) m0c hlm
  exact ⟨{
    neighborhood := W
    positive := Rp
    negative := Rm
    iVV := hW
    base_subset := hSW
    union_eq := hu
    inter_eq := hi
    gWf := hpc
    gWg := hmc
    dhw := Cp
    eiK := Cm
    dZI := hCp
    eDS := hCm
    dZH := cp
    fwD := cm
    fwC := fun s => congrArg (fun z : Rp => (z : X)) (hcp s)
    gWe := fun s => congrArg (fun z : Rm => (z : X)) (hcm s) }⟩
end amA
end
section
open Set Geometry
namespace Geometry.aIv
variable {E F : Type*}
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem abRj
    (W : aIv E) (hdim : Module.finrank ℝ E = 3)
    (dJV : W.bRc)
    (fxV : W.bwY)
    (bi8 : W.cxf) (gbN : W.aDx 0 ≠ 0)
    {D : Set F} (hD : Qf D) (hcv : Convex ℝ D)
    (hne : (interior D).Nonempty) (cMd : Module.finrank ℝ F = 3)
    (e : W.carrier ≃ₜ frontier D) (he : e.f8)
    {U : Set E} (hU : IsOpen U) (kok : Convex ℝ U) (hWU : W.carrier ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, W.height.linear v = 1 ∧ ∃ d s s' rim : Set E,
      c8 (ℝ × ℝ) d rim ∧
      c8 (ℝ × ℝ) s rim ∧
      c8 (ℝ × ℝ) s' rim ∧
      d ⊆ {x | W.height x = 0} ∧ d ∩ W.carrier = rim ∧
      s ∪ s' = W.carrier ∧ s ∩ s' = rim ∧
      s ∩ d = rim ∧ s' ∩ d = rim ∧ d ⊆ U ∧
      ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧ ∃ H G : E ≃ₜ E,
        (∀ K : SimplicialComplex ℝ E, K.faces.Finite →
          fF (H : E → E) K.space) ∧
        (∀ K : SimplicialComplex ℝ E, K.faces.Finite →
          fF (G : E → E) K.space) ∧
        (∀ x, x ∉ U → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |W.height x| → H x = x ∧ G x = x) ∧
        H '' U = U ∧ G '' U = U ∧
        ∃ L R : aIv E,
          L.carrier = H '' (s ∪ d) ∧ R.carrier = G '' (s' ∪ d) ∧
          L.height = W.height ∧ R.height = W.height ∧
          L.carrier ⊆ U ∧ R.carrier ⊆ U ∧
          L.complexity + R.complexity < W.complexity ∧
          L.bRc ∧ R.bRc ∧
          L.bwY ∧ R.bwY ∧
          L.cxf ∧ R.cxf ∧
          (∃ eL : L.carrier ≃ₜ frontier (aoI.aqr 1), eL.f8) ∧
          (∃ eR : R.carrier ≃ₜ frontier (aoI.aqr 1), eR.f8) := by
  classical
  obtain ⟨C, hC, ajv⟩ := bi8
  obtain ⟨m, n, P, q, hm, hP, kL, hpair, ajQ, hcount, _, aMH⟩ :=
    dJV 0 gbN
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨β, _, γ, _, ⟨M₀⟩, ⟨abRk⟩⟩ := aMH 1 zero_lt_one
  have hzero : W.height - AffineMap.const ℝ E 0 = W.height := by
    ext x
    change W.height x - 0 = W.height x
    exact sub_zero _
  have M : aml W.carrier W.height q β := hzero ▸ M₀
  have bby : aml W.carrier (-W.height) q γ := hzero ▸ abRk
  obtain ⟨δ, hδ, o8⟩ := W.abRl hC hε
  have rmz (c : ℝ) (hc : W.aDx c ≠ 0) (hc0 : c ≠ 0) : δ < |c| :=
    o8 c (Or.inr hc) hc0
  obtain ⟨η, _, M', koG, _, _, _, _, _, _, kO, l7, eEj, hlocal⟩ :=
    W.abRm he hD hcv hne cMd hC ajv M bby hδ.1
  obtain ⟨j, d, s₀, s₁, N, hd, hs₀, hs₁, aiW, hcap, hunion, hinter,
      _, _, hN, adi, hdN, _, _, _, _, _⟩ :=
    M'.m4G hdim n P hP hpair kL hD hcv hne cMd e he
  obtain ⟨ec⟩ := (P j).blL (hP j).2 (hP j).1
  obtain ⟨x, hxP, hxq⟩ :=
    (dZ1 ((P j).boundary ℝ) ec q).nonempty
  have hx : x ∈ W.carrier ∩ {y | W.height y = 0} :=
    kL.symm.subset (mem_iUnion.mpr ⟨j, hxP⟩)
  obtain ⟨v, hv⟩ := M'.knD hx hxq
  have hA : W.height.linear ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  have hdU : d ⊆ U := hd.iYq
    (P j) (hP j).2 (hP j).1 W.height hA hdim aiW kok (by
      rintro y ⟨i, rfl⟩
      exact hWU (kL.symm.subset (mem_iUnion.mpr ⟨j, (P j).aWK i⟩)).1)
  have axW {s : Set E} (hs : c8 (ℝ × ℝ) s ((P j).boundary ℝ))
      (hsW : s ⊆ W.carrier) : s ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun _ hx => hcap.subset ⟨hx.2, hsW hx.1⟩
    · exact fun _ hx => ⟨hs.1 hx, hd.1 hx⟩
  have aGe {s : Set E} (H : E ≃ₜ E) (hsW : s ⊆ W.carrier)
      (hHU : H '' U = U) : H '' (s ∪ d) ⊆ U :=
    (image_mono (union_subset (hsW.trans hWU) hdU)).trans hHU.subset
  by_cases hqP : q ∈ (P j).boundary ℝ
  · obtain ⟨s, s', _, hs, hs', hss, bnH, H, G,
        cWL, cWM, _, _, _, _, _, _, hfix, abC, _, _, _, _, _, _, _,
        _, abRn, _, eSS, gct, L, R, hL, hR, hLA, hRA,
        aRe, _, _, _, _, _, _, gcu, m60⟩ :=
      W.abRo M' koG
        n P hP hpair ajQ kL hcount j hqP hd hs₀ hs₁ hunion hinter
        aiW hcap N hN adi hdN hU hdU hδ.1
    obtain ⟨gcv, gcw⟩ := m60 dJV rmz
    obtain ⟨gcx, gcy⟩ := gcu fxV hlocal
    obtain ⟨hC', m61, m62⟩ := abRn C hC
      (fun c hc hc0 dwT => kO c hc hc0 (Or.inl dwT)) ajv
    have gcz : L.cxf := by
      refine ⟨insert 0 C, hC', ?_⟩
      simpa only [hL, hLA] using m61
    have gcA : R.cxf := by
      refine ⟨insert 0 C, hC', ?_⟩
      simpa only [hR, hRA] using m62
    have hHU : H '' U = U := H.fxp (fun x hx => (hfix x hx).1)
    have hGU : G '' U = U := G.fxp (fun x hx => (hfix x hx).2)
    have hsW : s ⊆ W.carrier := subset_union_left.trans hss.subset
    have iZi : s' ⊆ W.carrier := subset_union_right.trans hss.subset
    refine ⟨v, hv, d, s, s', (P j).boundary ℝ, hd, hs, hs', aiW, hcap, hss, bnH,
      axW hs hsW, axW hs' iZi, hdU, δ, hδ, H, G,
      cWL, cWM, hfix, abC, hHU, hGU,
      L, R, hL, hR, hLA, hRA, ?_, ?_, aRe, gcv, gcw,
      gcx, gcy, gcz, gcA, ?_, ?_⟩
    · rw [hL]
      exact aGe H hsW hHU
    · rw [hR]
      exact aGe G iZi hGU
    · rw [hL]
      exact eSS
    · rw [hR]
      exact gct
  · obtain ⟨s, s', _, hs, hs', hss, bnH, H, G,
        cWL, cWM, _, _, _, _, _, _, hfix, abC, _, _, _, _, _,
        m63, m65, _, eSS, gct, L, R, hL, hR, hLA, hRA,
        aRe, _, _, _, _, _, _, _, _, gcu, m60⟩ :=
      W.abRp M' koG
        l7 eEj hlocal n P hP hpair ajQ kL hcount j hqP
        hd hs₀ hs₁ hunion hinter aiW hcap N hN adi hdN hU hdU hδ.1
    obtain ⟨gcv, gcw⟩ := m60 dJV rmz
    obtain ⟨gcx, gcy⟩ := gcu fxV
    obtain ⟨_, _, p, _, _, _, _, _, _, abRq⟩ := m63
    obtain ⟨_, _, r, _, _, _, _, _, _, abRr⟩ := m65
    obtain ⟨hCL, m61⟩ := abRq C hC ajv
    obtain ⟨hCR, m62⟩ := abRr C hC ajv
    have gcz : L.cxf := by
      refine ⟨insert 0 (insert (W.height (H p)) C), hCL, ?_⟩
      simpa only [hL, hLA] using m61
    have gcA : R.cxf := by
      refine ⟨insert 0 (insert (W.height (G r)) C), hCR, ?_⟩
      simpa only [hR, hRA] using m62
    have hHU : H '' U = U := H.fxp (fun x hx => (hfix x hx).1)
    have hGU : G '' U = U := G.fxp (fun x hx => (hfix x hx).2)
    have hsW : s ⊆ W.carrier := subset_union_left.trans hss.subset
    have iZi : s' ⊆ W.carrier := subset_union_right.trans hss.subset
    refine ⟨v, hv, d, s, s', (P j).boundary ℝ, hd, hs, hs', aiW, hcap, hss, bnH,
      axW hs hsW, axW hs' iZi, hdU, δ, hδ, H, G,
      cWL, cWM, hfix, abC, hHU, hGU,
      L, R, hL, hR, hLA, hRA, ?_, ?_, aRe, gcv, gcw,
      gcx, gcy, gcz, gcA, ?_, ?_⟩
    · rw [hL]
      exact aGe H hsW hHU
    · rw [hR]
      exact aGe G iZi hGU
    · rw [hL]
      exact eSS
    · rw [hR]
      exact gct
end Geometry.aIv
end
section
open Set Geometry alF
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qi E] {n : ℕ}
theorem abHT
    (K : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) (c : ℝ) (P : Polygon E (n + 3))
    (hP : P.vH) (bOZ : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = c})
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (b : gb7 K (P (finRotate (n + 3) i)))
    (hpos : P (finRotate (n + 3) i) ∈ closure (K.space ∩ {x | c < A x}))
    (hneg : P (finRotate (n + 3) i) ∈ closure (K.space ∩ {x | A x < c}))
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ K.faces) (hcard : ∀ j, (s j).card = 3)
    (ha : ∀ j, P.atc t (if j then finRotate (n + 3) i else i) ∈
      intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (haC : ∀ j : Bool, cMS (P (finRotate (n + 3) i))
      (P.atc t (if j then finRotate (n + 3) i else i)) ∈ interior b.carrier)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hfzero : ∀ j, f j 0 = P.atc t (if j then finRotate (n + 3) i else i))
    {R : ℝ} (hR : 0 < R)
    (afn : ∀ j x, x ∈ box R →
      (f j x ∈ P.aT2 t (if j then finRotate (n + 3) i else i) ↔
        x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2))
    (bJQ : ∀ j x, A (f j x) = c + x.1.1)
    (awY : ∀ j x, x ∈ box R → (f j x ∈ K.space ↔ x.2 = 0))
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = c}))
    (aiW : d ⊆ {x | A x = c})
    (as2 : ∀ j x, x ∈ box R → x.1.1 = 0 → (f j x ∈ d ↔ 0 ≤ x.2))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (delta : ℝ) (H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
      (F : ((ℝ × ℝ) × ℝ) → E) (k : Bool → ℝ),
      delta ∈ Ioo 0 epsilon ∧ delta < R ∧ (∀ j, 0 < k j) ∧
      H.source = (cMS (P (finRotate (n + 3) i))) ⁻¹' interior b.carrier ∧
      F = H.symm ∘ aYr delta (-1) 1 ∧
      F '' box delta ⊆ H.source ∧
      fF F (box delta) ∧ InjOn F (box delta) ∧
      c8 ((ℝ × ℝ) × ℝ) (F '' box delta) (F '' cpZ delta) ∧
      (∀ x ∈ box delta, A (F x) = c + x.1.1) ∧
      (∀ x ∈ box delta, F x ∈ K.space ↔ x.2 = 0) ∧
      (∀ j u z, u ∈ Icc (-delta) delta → z ∈ Icc (-delta) delta →
        F ((u, if j then delta else -delta), z) = f j ((u, 0), z)) ∧
      (∀ j, f j '' box delta ⊆ H.source) ∧
      (∀ j x, x ∈ box delta →
        H (f j x) = ((x.1.1, (if j then 1 else -1) + k j * x.1.2), x.2)) ∧
      (∀ x ∈ box delta, H (F x) = aYr delta (-1) 1 x) ∧
      F '' (({0} ×ˢ Icc (-delta) delta) ×ˢ {0}) = P.aT2 t i := by
  classical
  let q := P (finRotate (n + 3) i)
  let tau := cMS q
  let K0 := gXd K q
  let Q := P.aUZ tau.toAffineEquiv.toAffineMap
  have bdF (j : Fin (n + 3)) : t j ∈ Icc (0 : ℝ) 1 :=
    ⟨(ht j).1.le, (ht j).2.le⟩
  have hqA : A q = c := (adi.subset (P.aWK _)).2
  have kB (x : E) : tau x = x - q := by
    change -q + x = x - q
    abel
  have m4B : tau q = 0 := by rw [kB, sub_self]
  have ju (x : E) : A.linear (tau x) = A x - c := by
    rw [kB]
    simpa only [vsub_eq_sub, hqA] using A.linearMap_vsub x q
  have wL (y : E) : A (tau.symm y) = c + A.linear y := by
    have h := ju (tau.symm y)
    rw [tau.apply_symm_apply] at h
    linarith
  have hKmem (x : E) : tau x ∈ K0.space ↔ x ∈ K.space := by
    rw [b.m4i]
    exact tau.injective.mem_set_image
  have oW : tau '' (K.space ∩ {x | A x = c}) = K0.space ∩ {x | A.linear x = 0} := by
    ext y
    obtain ⟨x, rfl⟩ := tau.surjective y
    rw [tau.injective.mem_set_image]
    simp only [mem_inter_iff, mem_ofPred_eq, hKmem, ju, sub_eq_zero]
  have mo : tau '' (K.space ∩ {x | c < A x}) =
      K0.space ∩ {x | 0 < A.linear x} := by
    ext y
    obtain ⟨x, rfl⟩ := tau.surjective y
    rw [tau.injective.mem_set_image]
    simp only [mem_inter_iff, mem_ofPred_eq, hKmem, ju, sub_pos]
  have abH : tau '' (K.space ∩ {x | A x < c}) =
      K0.space ∩ {x | A.linear x < 0} := by
    ext y
    obtain ⟨x, rfl⟩ := tau.surjective y
    rw [tau.injective.mem_set_image]
    simp only [mem_inter_iff, mem_ofPred_eq, hKmem, ju, sub_neg]
  have gpL : (0 : E) ∈ closure (K0.space ∩ {x | 0 < A.linear x}) := by
    rw [← mo]
    change (0 : E) ∈ closure (tau.toHomeomorph '' (K.space ∩ {x | c < A x}))
    rw [← tau.toHomeomorph.image_closure]
    exact ⟨q, hpos, m4B⟩
  have gb9 : (0 : E) ∈ closure (K0.space ∩ {x | A.linear x < 0}) := by
    rw [← abH]
    change (0 : E) ∈ closure (tau.toHomeomorph '' (K.space ∩ {x | A x < c}))
    rw [← tau.toHomeomorph.image_closure]
    exact ⟨q, hneg, m4B⟩
  have hQ : Q.vH :=
    P.dXC hP tau.toAffineEquiv.toAffineMap tau.injective
  have fMe : Function.Injective Q := tau.injective.comp bOZ
  have m4C : Q.boundary ℝ = K0.space ∩ {x | A.linear x = 0} := by
    rw [Polygon.bYD, adi]
    exact oW
  have hQzero : Q (finRotate (n + 3) i) = 0 := m4B
  have j8 (j : Fin (n + 3)) : Q.atc t j = tau (P.atc t j) := by
    change AffineMap.lineMap (tau (P j)) (tau (P (finRotate (n + 3) j))) (t j) =
      tau (AffineMap.lineMap (P j) (P (finRotate (n + 3) j)) (t j))
    exact (tau.toAffineEquiv.toAffineMap.apply_lineMap _ _ _).symm
  have ahG (a b : E) : tau '' segment ℝ a b = segment ℝ (tau a) (tau b) :=
    image_segment ℝ tau.toAffineEquiv.toAffineMap a b
  have rjc (j : Fin (n + 3)) : Q.aT2 t j = tau '' P.aT2 t j := by
    rw [Q.gca t bdF j, P.gca t bdF j,
      image_union, ahG, ahG, j8, j8]
    rfl
  let s0 (j : Bool) := (s j).image tau
  have hs0 (j : Bool) : s0 j ∈ K0.faces := by
    change (s j).image tau ∈
      ((K.wY tau.toContinuousAffineMap).afc tau.injective.injOn).faces
    rw [(K.wY tau.toContinuousAffineMap).aq0 tau.injective.injOn]
    exact mem_image_of_mem _ (hs j)
  have hcard0 (j : Bool) : (s0 j).card = 3 :=
    (Finset.card_image_iff.mpr tau.injective.injOn).trans (hcard j)
  have aJQ (j : Bool) : convexHull ℝ (s0 j : Set E) =
      tau '' convexHull ℝ (s j : Set E) := by
    dsimp only [s0]
    rw [Finset.coe_image]
    exact ((K.wY tau.toContinuousAffineMap).image_convexHull (hs j)).symm
  have ha0 (j : Bool) : Q.atc t (if j then finRotate (n + 3) i else i) ∈
      intrinsicInterior ℝ (convexHull ℝ (s0 j : Set E)) := by
    rw [j8, aJQ, tau.intrinsicInterior_image]
    exact mem_image_of_mem tau (ha j)
  have haC0 (j : Bool) : Q.atc t (if j then finRotate (n + 3) i else i) ∈
      interior b.carrier := by rw [j8]; exact haC j
  let f0 (j : Bool) := (f j).trans tau
  have abH0 (j : Bool) : f0 j 0 = Q.atc t (if j then finRotate (n + 3) i else i) := by
    change tau (f j 0) = _
    rw [hfzero, j8]
  have eNY (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R) :
      f0 j x ∈ Q.aT2 t (if j then finRotate (n + 3) i else i) ↔
        x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2 := by
    change tau (f j x) ∈ Q.aT2 t _ ↔ _
    rw [rjc, tau.injective.mem_set_image]
    exact afn j x hx
  have abH1 (j : Bool) (x : (ℝ × ℝ) × ℝ) : A.linear (f0 j x) = x.1.1 := by
    change A.linear (tau (f j x)) = _
    rw [ju, bJQ, add_sub_cancel_left]
  have abH2 (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R) :
      f0 j x ∈ K0.space ↔ x.2 = 0 :=
    (hKmem (f j x)).trans (awY j x hx)
  have hd0 : c8 (ℝ × ℝ) (tau '' d) (K0.space ∩ {x | A.linear x = 0}) := by
    have h := hd.affine_image tau.toContinuousAffineMap tau.injective.injOn
    change c8 (ℝ × ℝ) (tau '' d)
      (tau '' (K.space ∩ {x | A x = c})) at h
    rwa [oW] at h
  have abH3 : tau '' d ⊆ {x | A.linear x = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    change A.linear (tau x) = 0
    rw [ju, aiW hx, sub_self]
  have bvB (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R) (hx0 : x.1.1 = 0) :
      f0 j x ∈ tau '' d ↔ 0 ≤ x.2 := by
    change tau (f j x) ∈ tau '' d ↔ _
    rw [tau.injective.mem_set_image]
    exact as2 j x hx hx0
  let ι := ↥b.halfspaces
  let : Nonempty ι := by
    obtain ⟨Z, hZ⟩ := b.m4s
    exact ⟨⟨Z, hZ⟩⟩
  let Z : ι → E →ₗ[ℝ] ℝ := fun j => j.val
  have hZ (j : ι) : Z j ≠ 0 := b.m4t j.val j.property
  have hrep : b.carrier = {x | ∀ j, Z j x ≤ 1} := by
    rw [b.m4u]
    ext x
    constructor
    · intro hx j
      exact hx j.val j.property
    · intro hx L hL
      exact hx ⟨L, hL⟩
  obtain ⟨delta, H0, F0, k, hdelta, dB9, hk, bmh, abH4, abH5,
      abH6, abH7, eAX, abH8, abH9, abIa, abIb,
      abIc, abId, abIe⟩ :=
    K0.abIf b.m4h b.m4j
      b.auxiliary b.m4k b.m4l b.pure b.m4n b.m4m
      b.m4o hdim A.linear gpL gb9 Q hQ fMe m4C t ht i hQzero
      b.compact b.convex b.knw b.m4p b.m4q b.m4r
      Z hZ hrep b.iYF b.m4v b.m4w
      s0 hs0 hcard0 ha0 haC0 f0 abH0 hR eNY abH1 abH2 hd0 abH3 bvB hepsilon
  let H := tau.toHomeomorph.transOpenPartialHomeomorph H0
  let F : ((ℝ × ℝ) × ℝ) → E := tau.symm ∘ F0
  have hsource : H.source = tau ⁻¹' interior b.carrier := by
    change tau ⁻¹' H0.source = tau ⁻¹' interior b.carrier
    rw [bmh]
  refine ⟨delta, H, F, k, hdelta, dB9, hk, hsource, ?_, ?_,
    abH6.postcomp tau.symm.toContinuousAffineMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    change tau.symm (F0 x) = tau.symm (H0.symm (aYr delta (-1) 1 x))
    exact congrArg (fun g : ((ℝ × ℝ) × ℝ) → E => tau.symm (g x)) abH4
  · rintro _ ⟨x, hx, rfl⟩
    change tau (tau.symm (F0 x)) ∈ H0.source
    rw [tau.apply_symm_apply]
    exact abH5 (mem_image_of_mem _ hx)
  · intro x hx y hy heq
    exact abH7 hx hy (tau.symm.injective heq)
  · have h := eAX.affine_image tau.symm.toContinuousAffineMap tau.symm.injective.injOn
    change c8 ((ℝ × ℝ) × ℝ) (tau.symm '' (F0 '' box delta))
      (tau.symm '' (F0 '' cpZ delta)) at h
    rw [image_image, image_image] at h
    exact h
  · intro x hx
    change A (tau.symm (F0 x)) = c + x.1.1
    rw [wL, abH8 x hx]
  · intro x hx
    have h := (hKmem (tau.symm (F0 x))).symm
    rw [tau.apply_symm_apply] at h
    exact h.trans (abH9 x hx)
  · intro j u z hu hz
    change tau.symm (F0 ((u, if j then delta else -delta), z)) = _
    rw [abIa j u z hu hz]
    exact tau.symm_apply_apply _
  · intro j
    rintro _ ⟨x, hx, rfl⟩
    change tau (f j x) ∈ H0.source
    exact abIb j (mem_image_of_mem _ hx)
  · intro j x hx
    change H0 (tau (f j x)) = _
    exact abIc j x hx
  · intro x hx
    change H0 (tau (tau.symm (F0 x))) = _
    rw [tau.apply_symm_apply]
    exact abId x hx
  · calc
      F '' (({0} ×ˢ Icc (-delta) delta) ×ˢ {0}) =
          tau.symm '' (F0 '' (({0} ×ˢ Icc (-delta) delta) ×ˢ {0})) :=
        (image_image tau.symm F0 _).symm
      _ = tau.symm '' (tau '' P.aT2 t i) := by rw [abIe, rjc]
      _ = P.aT2 t i := by simp only [image_image, tau.symm_apply_apply, image_id']
end PoincareMT.aY.a3B
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def iLF : SimpleGraph (dsJ F T hT) :=
  (f5s F T hT P).toSimpleGraph.comap (fun v => ⟨v, Set.mem_univ _⟩)
theorem qJ3 (x y : dsJ F T hT) :
    (iLF F T hT P).Adj x y ↔
      ∃ i, (f5s F T hT P).IsLink i x y := by
  let : (f5s F T hT P).Loopless := aahi F T hT P
  exact Graph.toSimpleGraph_adj_iff _ _
def qJ4 : Type u := (iLF F T hT P).ConnectedComponent
instance : Qb (qJ4 F T hT P) := ⊥
instance : DiscreteTopology (qJ4 F T hT P) := ⟨rfl⟩
namespace auV
variable {F T hT} {i : Fin (F.event T hT).w6} (Q : auV F T hT i)
theorem mzQ (x : bQD F T hT)
    (hx : x.val ∈ Q.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0)) :
    ConnectedComponents.mk x = ConnectedComponents.mk Q.cDI := by
  have h := Q.aaf0 Q.cDI rfl hx
  rw [connectedComponentIn_eq_image
    (show Q.cDI.val ∈ interior (F.event T hT).acu from
      Q.cDI.property)] at h
  obtain ⟨y, hy, heq⟩ := h
  have heq' : y = x := Subtype.ext heq
  rw [heq'] at hy
  exact ConnectedComponents.coe_eq_coe'.mpr hy
theorem mzS (x : azS F T hT)
    (hx : x.val ∈ Q.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) :
    ConnectedComponents.mk x = ConnectedComponents.mk Q.bDM := by
  apply Q.kaG
  rwa [Q.f48]
end auV
end PoincareMT.M38
end
