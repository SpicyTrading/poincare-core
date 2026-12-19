/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem mqW
    {g : E2 → E2} {U : Set E2} (hU : IsOpen U) (hg : ContDiffOn Real ∞ g U)
    (h0 : 0 ∈ U) (hbij : Bijective (fderiv Real g 0)) :
    ∃ r > 0, closedBall (0 : E2) r ⊆ U ∧
      ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        ∀ x ∈ closedBall (0 : E2) r, G x = g x := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv Real g 0)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hg0 : ContDiffAt Real ∞ g 0 := hg.contDiffAt (hU.mem_nhds h0)
  have hd : HasFDerivAt g L.toContinuousLinearMap 0 :=
    (hg0.differentiableAt (by simp)).hasFDerivAt
  let Q := hg0.toOpenPartialHomeomorph g hd (by simp)
  let V := U ∩ (fderiv Real g) ⁻¹'
    range (fun B : E2 ≃L[Real] E2 => B.toContinuousLinearMap)
  have hV : IsOpen V :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have h0V : (0 : E2) ∈ V := ⟨h0, L, rfl⟩
  have hloc : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g V := by
    apply Poincare.emz hV
      (hg.mono inter_subset_left).contMDiffOn
    rintro x ⟨_, B, hB⟩
    rw [mfderiv_eq_fderiv, ← hB]
    exact B.bijective
  have h0Q : (0 : E2) ∈ Q.source := hg0.mem_toOpenPartialHomeomorph_source hd (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hV.inter Q.open_source).mem_nhds ⟨h0V, h0Q⟩)
  obtain ⟨G, hG⟩ := iHj hr g
    (fun x hx y hy hxy => Q.injOn (hball hx).2 (hball hy).2 hxy)
    (fun x hx => hloc ⟨x, (hball hx).1⟩)
  exact ⟨r, hr, fun x hx => (hball hx).1.1, G, hG⟩
private def bJR : E3 →L[Real] E2 :=
  LinearMap.toContinuousLinearMap {
    toFun := Saddle.toE2
    map_add' := by intro x y; ext i; fin_cases i <;> simp [Saddle.toE2]
    map_smul' := by intro c x; ext i; fin_cases i <;> simp [Saddle.toE2] }
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem zAr
    (F : S2 → E3) (hF : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => F q 2) p = 0) :
    ∃ r > 0, closedBall (0 : E2) r ⊆ e.source ∧
      ∃ R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        ∀ x ∈ closedBall (0 : E2) r,
          R x = Saddle.toE2 (F (e x)) := by
  subst p
  let c : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  have c3R : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e 0 :=
    ⟨c, he0, fun _ _ => rfl⟩
  let H : E2 → E3 := F ∘ e
  have hH : ContDiffOn Real ∞ H e.source :=
    (hF.contMDiff.comp_contMDiffOn he).contDiffOn
  have hH0 : ContDiffAt Real ∞ H 0 := hH.contDiffAt (e.open_source.mem_nhds he0)
  have hchain : fderiv Real H 0 = (mfderiv (𝓡 2) (𝓡 3) F (e 0)).comp
      (mfderiv (𝓡 2) (𝓡 2) e 0) := by
    have h := mfderiv_comp 0
      ((hF.contMDiff (e 0)).mdifferentiableAt (by simp))
      (c3R.mdifferentiableAt (by simp))
    rwa [mfderiv_eq_fderiv] at h
  have hinj : Injective (fderiv Real H 0) := by
    rw [hchain]
    exact (ccE hF (e 0)).comp
      (c3R.mfderivToContinuousLinearEquiv (by simp)).injective
  have hzero : (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).comp
      (fderiv Real H 0) = 0 := by
    have h := mfderiv_comp 0
      (((EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contMDiff.comp
        hF.contMDiff) (e 0) |>.mdifferentiableAt
          (by simp)) (c3R.mdifferentiableAt (by simp))
    have hc0 : mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => F q 2) (e 0) = 0 := by
      exact hc
    change mfderiv (𝓡 2) 𝓘(Real, Real)
      ((fun q => F q 2) ∘ e) 0 =
      (mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => F q 2) (e 0)).comp
          (mfderiv (𝓡 2) (𝓡 2) e 0) at h
    rw [hc0, ContinuousLinearMap.zero_comp] at h
    have hd := (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).hasFDerivAt.comp 0
      (hH0.differentiableAt (by simp)).hasFDerivAt
    rw [mfderiv_eq_fderiv] at h
    rw [← hd.fderiv]
    change fderiv Real ((fun q : S2 => F q 2) ∘ e) 0 = 0
    exact h
  have grs := bJR.hasFDerivAt.comp 0
    (hH0.differentiableAt (by simp)).hasFDerivAt
  apply mqW e.open_source
    (bJR.contDiff.comp_contDiffOn hH) he0
  rw [grs.fderiv]
  have hi : Injective (bJR.comp (fderiv Real H 0)) := by
    intro u v huv
    apply hinj
    have hz (x : E2) : fderiv Real H 0 x 2 = 0 :=
      congrArg (fun L : E2 →L[Real] Real => L x) hzero
    ext i
    fin_cases i
    · exact congrArg (fun x : E2 => x 0) huv
    · exact congrArg (fun x : E2 => x 1) huv
    · exact (hz u).trans (hz v).symm
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
private theorem zAs
    (hg : g ∈ M.tree.leaves) (J : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (J ∘ g) := by
  have hge := M.tree.bhS hg
  apply Poincare.Geometry.Manifold.bj0
    (J.contMDiff.comp hge.contMDiff) (J.injective.comp hge.isEmbedding.injective)
  intro q
  rw [mfderiv_comp q ((J.contMDiff (g q)).mdifferentiableAt (by simp))
    ((hge.contMDiff q).mdifferentiableAt (by simp))]
  exact (J.mfderivToContinuousLinearEquiv (by simp) (g q)).injective.comp
    (ccE hge q)
theorem zAt
    (hg : g ∈ M.tree.leaves)
    (J : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hJ : ∀ y, J y 2 = inner Real (M.v : E3) y)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0) :
    ∃ r > 0, closedBall (0 : E2) r ⊆ e.source ∧
      ∃ R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        ∀ x ∈ closedBall (0 : E2) r, R x = Saddle.toE2 (J (g (e x))) := by
  apply zAr (J ∘ g)
    (zAs hg J) he0 hep he hei
  change mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => J (g q) 2) p = 0
  have hh : (fun q => J (g q) 2) = (fun q => inner Real (M.v : E3) (g q)) :=
    funext (fun q => hJ (g q))
  rw [hh]
  exact hc
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real}
@[simp] theorem qrO (S : aAp f v c R) :
    S.reflected.dGX = Neg.neg '' S.dGW := by
  rw [dGX, dGW, image_image]
  apply image_congr
  intro x _
  exact aWU S.avY (S.aKs x)
@[simp] theorem qrN (S : aAp f v c R) :
    S.reflected.dGW = Neg.neg '' S.dGX := by
  rw [dGW, dGX, image_image]
  apply image_congr
  intro x _
  exact aWU S.avY (S.aKt x)
end aAp
namespace beu
variable {v : E3} {A : Finset Real} {f : S2 → E3}
def reflected (hv : ‖v‖ = 1) (T : beu v A f) :
    beu v (A.image Neg.neg) (arS hv ∘ f) := by
  classical
  induction T with
  | leaf hf hav =>
    refine .leaf (aAp.gN8 (arS hv) hf) ?_
    intro c hc q heq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    apply hav k hk q
    simpa only [comp_apply, aWU, neg_inj] using heq
  | @branch f c R hc hsep S tm tp ihm ihp =>
    refine .branch (c := -c) (R := R) (Finset.mem_image.mpr ⟨c, hc, rfl⟩) ?_
      S.reflected ihp ihm
    intro k hk hkc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjc : j ≠ c := fun heq => hkc (congrArg Neg.neg heq)
    simpa only [neg_sub_neg, abs_sub_comm] using hsep j hj hjc
theorem zDS (hv : ‖v‖ = 1) (T : beu v A f) :
    (T.reflected hv).leaves = T.leaves.reverse.map (fun g => arS hv ∘ g) := by
  induction T with
  | leaf hf hav => simp [reflected, leaves]
  | branch hc hsep S tm tp ihm ihp =>
    change (tp.reflected hv).leaves ++ (tm.reflected hv).leaves =
      (tm.leaves ++ tp.leaves).reverse.map (fun g => arS hv ∘ g)
    rw [ihm, ihp, List.reverse_append, List.map_append]
theorem zDT (hv : ‖v‖ = 1) (T : beu v A f)
    (g : S2 → E3) :
    g ∈ (T.reflected hv).leaves ↔ ∃ g₀ ∈ T.leaves, arS hv ∘ g₀ = g := by
  rw [zDS]
  simp only [List.mem_map, List.mem_reverse]
theorem zDU (hv : ‖v‖ = 1) (T : beu v A f)
    {g : S2 → E3} (hg : g ∈ T.leaves) :
    arS hv ∘ g ∈ (T.reflected hv).leaves :=
  (T.zDT hv _).mpr ⟨g, hg, rfl⟩
theorem aIS.reflected (hv : ‖v‖ = 1) {T : beu v A f} {B : Set Real}
    (hT : T.aIS B) : (T.reflected hv).aIS (Neg.neg '' B) := by
  induction T with
  | leaf => trivial
  | branch hc hsep S tm tp ihm ihp =>
    refine ⟨?_, ihp hT.2.2, ihm hT.2.1⟩
    rintro k ⟨j, hj, rfl⟩
    simpa only [neg_sub_neg, abs_sub_comm] using hT.1 j hj
theorem a4M.reflected (hv : ‖v‖ = 1) {T : beu v A f}
    (hT : T.a4M) : (T.reflected hv).a4M := by
  induction T with
  | leaf => trivial
  | branch hc hsep S tm tp ihm ihp =>
    refine ⟨?_, ?_, ihp hT.2.2.2, ihm hT.2.2.1⟩
    · change (tp.reflected hv).aIS S.reflected.dGX
      rw [S.qrO]
      exact hT.2.1.reflected hv
    · change (tm.reflected hv).aIS S.reflected.dGW
      rw [S.qrN]
      exact hT.1.reflected hv
end beu
end Poincare.Manifold.kG
end
end
