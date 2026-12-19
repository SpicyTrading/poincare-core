/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part207
local notation:max "Qa" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open scoped ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Z" =>
  (ahr.smulRight ahr : aaT 3)
local notation "Z₂" => ((Z, 0, 0) : afh 3)
noncomputable local instance afmM :
    Qa (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmN :
    NormedSpace ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmO :
    Qa (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afmP :
    NormedSpace ℝ (afh 3) := Prod.normedSpace
noncomputable local instance afmQ :
    IsTopologicalAddGroup (afh 3) := SeminormedAddCommGroup.toIsTopologicalAddGroup
noncomputable local instance afmR :
    Qa (E →L[ℝ] afh 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmS :
    NormedSpace ℝ (E →L[ℝ] afh 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmT :
    IsTopologicalAddGroup (E →L[ℝ] afh 3) :=
      SeminormedAddCommGroup.toIsTopologicalAddGroup
noncomputable local instance afmU :
    Qa (E →L[ℝ] E →L[ℝ] afh 3) :=
      ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmV :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] afh 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance timeJetArrayNormedGroup :
    Qa (Fin 3 → afh 3) := Pi.normedAddCommGroup
noncomputable local instance timeJetArrayNormedSpace :
    NormedSpace ℝ (Fin 3 → afh 3) := Pi.normedSpace
noncomputable local instance timeJetFourJetNormedGroup :
    Qa (byL 3) := Prod.normedAddCommGroup
noncomputable local instance timeJetFourJetNormedSpace :
    NormedSpace ℝ (byL 3) := Prod.normedSpace
theorem ypz (m : ℕ) (t : ℝ) (x : E) :
    iteratedFDeriv ℝ m (apG t) x =
      (1 - t) • iteratedFDeriv ℝ m asv x +
        t • iteratedFDeriv ℝ m (fun _ : E => Z) x := by
  have hs : ContDiffAt ℝ (m : ℕ∞ω) asv x :=
    cmW.contDiffAt.of_le (by exact_mod_cast le_top)
  have hz : ContDiffAt ℝ (m : ℕ∞ω) (fun _ : E => Z) x := contDiffAt_const
  change iteratedFDeriv ℝ m ((1 - t) • asv + t • (fun _ : E => Z)) x = _
  calc
    _ = iteratedFDeriv ℝ m ((1 - t) • asv) x +
        iteratedFDeriv ℝ m (t • (fun _ : E => Z)) x :=
      iteratedFDeriv_add_apply (hs.const_smul (1 - t)) (hz.const_smul t)
    _ = _ := by rw [iteratedFDeriv_const_smul_apply hs, iteratedFDeriv_const_smul_apply hz]
theorem ypA (m : ℕ) (x : E) :
    Continuous (fun t : ℝ => iteratedFDeriv ℝ m (apG t) x) := by
  simp_rw [ypz]
  fun_prop
theorem p0t (t : ℝ) (x : E) :
    aax (apG t) x =
      (1 - t) • aax asv x + t • Z₂ := by
  simp only [aax, gE8,
    lMj, apG,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
set_option synthInstance.maxHeartbeats 400000 in
theorem p0u (t : ℝ) (x : E) :
    fderiv ℝ (aax (apG t)) x =
      (1 - t) • fderiv ℝ (aax asv) x := by
  have heq : aax (apG t) =
      fun y => (1 - t) • aax asv y + t • Z₂ :=
    funext (p0t t)
  have hJ : ContDiffAt ℝ ∞ (aax asv) x :=
    c2A cmW.contDiffAt
  have hD : HasFDerivAt (aax asv)
      (fderiv ℝ (aax asv) x) x :=
    (hJ.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt
      (fun y => (1 - t) • aax asv y + t • Z₂)
      ((1 - t) • fderiv ℝ (aax asv) x) x :=
    (hD.const_smul (1 - t)).add_const (t • Z₂)
  rw [heq]
  exact hA.fderiv
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem ypB (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (aax (apG t))) x =
      (1 - t) • fderiv ℝ (fderiv ℝ (aax asv)) x := by
  have heq : fderiv ℝ (aax (apG t)) =
      fun y => (1 - t) • fderiv ℝ (aax asv) y :=
    funext (p0u t)
  have hJ : ContDiffAt ℝ ∞ (aax asv) x :=
    c2A cmW.contDiffAt
  have hD : HasFDerivAt (fderiv ℝ (aax asv))
      (fderiv ℝ (fderiv ℝ (aax asv)) x) x :=
    ((hJ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [heq]
  exact (hD.const_smul (1 - t)).fderiv
theorem ypC (t : ℝ) (x : E) :
    a6Y (apG t) x =
      ((1 - t) • aax asv x + t • Z₂,
        (fun i => (1 - t) • (a6Y asv x).2.1 i),
        (fun i j => (1 - t) • (a6Y asv x).2.2 i j)) := by
  simp only [a6Y, p0t,
    p0u, ypB,
    smul_apply]
theorem ypn (x : E) :
    Continuous (fun t : ℝ => a6Y (apG t) x) := by
  simp_rw [ypC]
  fun_prop
end PoincareMT.M45
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
theorem zOl
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A B : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    {d₁ d₂ b s₁ s₂ : Real} (hd₁ : d₁ < b) (hd₂ : d₂ < b)
    (hs₁ : s₁ < 0) (hs₂ : s₂ < 0)
    {C₁ C₂ : Set E3}
    (N₁ N₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hN₁ : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, N₁ y = y)
    (hN₂ : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, N₂ y = y)
    {δ : Real} (hδ : 0 < δ)
    (hagree : EqOn N₁ N₂ {y | b - δ ≤ inner Real v y})
    (ju : ∀ y, b - δ ≤ inner Real v y → inner Real v (N₁ y) = inner Real v y)
    (b58 : N₁ '' C₁ =
      agE hv d₁ s₁ hs₁.ne A '' ah3 v ∪
        aYk (range γ) d₁ b)
    (frv : N₂ '' C₂ =
      agE hv d₂ s₂ hs₂.ne B '' ah3 v ∪
        aYk (range γ) d₂ b) :
    ∃ K : Set E3, IsCompact K ∧
      ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, F y = y) ∧
        (∃ η : Real, 0 < η ∧ EqOn F id {y | b - η ≤ inner Real v y}) ∧ F '' C₁ = C₂ := by
  obtain ⟨c, _, hcb, K, hK, F, hfix, kF, himage⟩ :=
    qxd hv γ hγ A B hA hB hd₁ hd₂ hs₁ hs₂
  obtain ⟨K₁, hK₁, eIR⟩ := hN₁
  obtain ⟨K₂, hK₂, fEA⟩ := hN₂
  let η := min δ ((b - c) / 2)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηc : η ≤ (b - c) / 2 := min_le_right _ _
  let G := (N₁.trans F).trans N₂.symm
  refine ⟨K₁ ∪ K ∪ K₂, (hK₁.union hK).union hK₂, G, ?_, ?_, ?_⟩
  · intro y hy
    change N₂.symm (F (N₁ y)) = y
    rw [eIR y (fun h => hy (Or.inl (Or.inl h))),
      hfix y (fun h => hy (Or.inl (Or.inr h)))]
    apply N₂.injective
    change N₂ (N₂.symm y) = N₂ y
    rw [N₂.apply_symm_apply, fEA y (fun h => hy (Or.inr h))]
  · refine ⟨η, hη, ?_⟩
    intro y hy
    have hyδ : b - δ ≤ inner Real v y := by change b - η ≤ inner Real v y at hy; linarith
    change N₂.symm (F (N₁ y)) = y
    rw [kF _ (by rw [ju y hyδ]; change b - η ≤ inner Real v y at hy; linarith),
      hagree hyδ, N₂.symm_apply_apply]
  · change (N₂.symm ∘ F ∘ N₁) '' C₁ = C₂
    rw [image_comp, image_comp, b58, himage, ← frv, image_image]
    simp only [N₂.symm_apply_apply, image_id']
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
open Set amA
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abvO
    {X ι : Type*} [MetricSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {P : Set X}
    (hP : j3 e P) (hF : IsCompact (frontier P))
    (hne : (frontier P).Nonempty) :
    ∃ U : Set X, IsOpen U ∧ frontier P ⊆ U ∧
      ∃ H : (frontier P × Ioo (-1 : ℝ) 1) ≃ₜ U,
        (∀ x, (H (aT1 x) : X) = (x : X)) ∧
        (∀ z, (H z : X) ∈ P ↔ 0 ≤ (z.2 : ℝ)) ∧
        ∀ z, (H z : X) ∈ frontier P ↔ (z.2 : ℝ) = 0 := by
  obtain ⟨C, mo, _⟩ := hP.abvH hF hne
  refine ⟨C.cxb, C.klF,
    C.iVT.trans subset_union_left,
    C.cMN, C.ga5, ?_, C.iWn⟩
  intro z
  simpa only [mo] using C.kl9 z
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem abuK
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {D s : Set E} {U : Set X} {g : E → X} {S : Set (Set E)}
    (hg : ContinuousOn g D) (hU : IsOpen U) (hsD : s ⊆ interior D)
    (hsU : MapsTo g s U) (hS : S.Finite) (hs : s ∈ S)
    (hclosed : ∀ t ∈ S, IsClosed t) (hdisj : S.PairwiseDisjoint id) :
    ∃ W : Set E, IsOpen W ∧ s ⊆ W ∧ W ⊆ interior D ∧ MapsTo g W U ∧
      W ∩ (⋃ t ∈ S, t) = s := by
  let T := ⋃ t ∈ S \ {s}, t
  have hT : IsClosed T := hS.sdiff.isClosed_biUnion fun t ht => hclosed t ht.1
  let W := (interior D ∩ g ⁻¹' U) \ T
  have hW : IsOpen W :=
    ((hg.mono interior_subset).isOpen_inter_preimage isOpen_interior hU).sdiff hT
  have hsW : s ⊆ W := by
    intro x hx
    refine ⟨⟨hsD hx, hsU hx⟩, ?_⟩
    intro hxT
    obtain ⟨t, ⟨ht, hts⟩, hxt⟩ := mem_iUnion₂.mp hxT
    exact Set.disjoint_left.mp (hdisj ht hs (fun heq => hts heq)) hxt hx
  refine ⟨W, hW, hsW, fun _ hx => hx.1.1, fun _ hx => hx.1.2, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxW, hxS⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxS
    by_cases hts : t = s
    · exact hts ▸ hxt
    · exact (hxW.2 (mem_iUnion₂.mpr ⟨t, ⟨ht, hts⟩, hxt⟩)).elim
  · intro x hx
    exact ⟨hsW hx, mem_iUnion₂.mpr ⟨s, hs, hx⟩⟩
theorem abuL
    {E : Type*} {B W A s : Set E} {S : Set (Set E)}
    (hB : B ∩ (⋃ t ∈ S, t) = s) (hW : W ∩ (⋃ t ∈ S, t) = s)
    (hBA : B ⊆ A) (hA : A ⊆ B ∪ W) :
    A ∩ (⋃ t ∈ S, t) = s := by
  apply Subset.antisymm
  · rintro x ⟨hxA, hxS⟩
    rcases hA hxA with hxB | hxW
    · exact hB.subset ⟨hxB, hxS⟩
    · exact hW.subset ⟨hxW, hxS⟩
  · intro x hx
    exact ⟨hBA (hB.superset hx).1, (hB.superset hx).2⟩
end PoincareMT.aY
end
