/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Metrizable.Uniformity
import PoincareCore.Part253
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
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
private instance : Fact (0 < (4 * (128 : ℝ))) := ⟨by norm_num⟩
theorem m8c
    {ι : Type*} (e : ι → OpenPartialHomeomorph X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) =
      (wQ phi u v ∩ frontier R) ∪
        (v7 phi theta ∪ v7 phi theta'))
    (hdis : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : OpenPartialHomeomorph X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    let N := wQ phi u v
    let S : Set (frontier N) := Subtype.val ⁻¹' v7 phi theta
    let O : Set (frontier N) :=
      Subtype.val ⁻¹' ((N ∩ frontier R) ∪ v7 phi theta')
    v7 phi theta ⊆ frontier N ∧
      IsClosed S ∧ IsClosed O ∧ S ∪ O = univ ∧
      (∀ x : frontier N, x ∈ S ∩ O ↔ (x : X) ∈ v7 phi theta ∩ frontier R) ∧
      IsCompact (S ∩ O) ∧ (S ∩ O).Nonempty ∧
      ∀ x : ↥(S ∩ O),
        ∃ T : OpenPartialHomeomorph (frontier N) (ℝ × ℝ), (x : frontier N) ∈ T.source ∧
          (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
          ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0 := by
  classical
  let : TopologicalSpace.MetrizableSpace
      ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let N := wQ phi u v
  let S0 := v7 phi theta
  let S1 := v7 phi theta'
  have hSF : S0 ⊆ frontier N := fun _ hx => cW.symm.subset (Or.inr (Or.inl hx))
  have hSN : S0 ⊆ N := hSF.trans he.closed.frontier_subset
  let S : Set (frontier N) := Subtype.val ⁻¹' S0
  let O : Set (frontier N) := Subtype.val ⁻¹' ((N ∩ frontier R) ∪ S1)
  have hSc : IsClosed S := (b3K phi theta).isClosed.preimage continuous_subtype_val
  have hOc : IsClosed O :=
    ((he.closed.inter isClosed_frontier).union
      (b3K phi theta').isClosed).preimage continuous_subtype_val
  have hcover : S ∪ O = univ := by
    apply eq_univ_of_forall
    intro x
    have hx := cW.subset x.property
    change (x : X) ∈ S0 ∨ (x : X) ∈ (N ∩ frontier R) ∪ S1
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  have lW (x : frontier N) : x ∈ S ∩ O ↔ (x : X) ∈ S0 ∩ frontier R := by
    change ((x : X) ∈ S0 ∧ ((x : X) ∈ N ∩ frontier R ∨ (x : X) ∈ S1)) ↔ _
    constructor
    · rintro ⟨hx, aFd | cDT⟩
      · exact ⟨hx, aFd.2⟩
      · exact (disjoint_left.mp hdis hx cDT).elim
    · intro hx
      exact ⟨hx.1, Or.inl ⟨hSN hx.1, hx.2⟩⟩
  have abVm : S ∩ O = (Subtype.val : frontier N → X) ⁻¹' (S0 ∩ frontier R) :=
    Set.ext lW
  have hcompact : IsCompact (S ∩ O) := by
    rw [abVm]
    apply Topology.IsInducing.subtypeVal.isCompact_preimage'
      ((b3K phi theta).inter_right isClosed_frontier)
    simpa only [Subtype.range_coe] using inter_subset_left.trans hSF
  let d0b : ↥(S ∩ O) ≃ₜ ↥(S0 ∩ frontier R) :=
    { toFun := fun x => ⟨x.val.val, (lW x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, hSF x.property.1⟩, (lW _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hne : (S ∩ O).Nonempty := by
    let b : Metric.closedBall (0 : Fin 1 → ℝ) 1 := ⟨fun _ => 1, by simp⟩
    let z : dJY := ⟨(b, 0), by simp [dJY, b]⟩
    let x := d0b.symm ((dhS phi theta F).symm z)
    exact ⟨x, x.property⟩
  have hlocal (x : ↥(S ∩ O)) :
      ∃ T : OpenPartialHomeomorph (frontier N) (ℝ × ℝ), (x : frontier N) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0 := by
    have aLw := (lW x.val).mp x.property
    obtain ⟨psi, lambda, w, z, G, hpw, hpz, hlz, hxG, hGN, hGO, hGS⟩ :=
      aij x.val.val aLw
    let G' := G.restr S1ᶜ
    have hS1c : IsOpen S1ᶜ := (b3K phi theta').isClosed.isOpen_compl
    have dJo : G'.source = G.source ∩ S1ᶜ := G.restr_source' S1ᶜ hS1c
    have gcQ : x.val.val ∈ G'.source := by
      rw [dJo]
      exact ⟨hxG, fun hx1 => disjoint_left.mp hdis aLw.1 hx1⟩
    have hN' (y : X) (hy : y ∈ G'.source) : y ∈ N ↔ 0 ≤ psi (G' y) :=
      hGN y ((dJo.subset hy).1)
    have hS' (y : X) (hy : y ∈ G'.source) :
        y ∈ S0 ↔ psi (G' y) = 0 ∧ lambda (G' y) ≤ 0 := hGS y ((dJo.subset hy).1)
    have hO' (y : X) (hy : y ∈ G'.source) :
        y ∈ (N ∩ frontier R) ∪ S1 ↔ psi (G' y) = 0 ∧ 0 ≤ lambda (G' y) := by
      have hy1 : y ∉ S1 := (dJo.subset hy).2
      rw [mem_union, or_iff_left hy1]
      exact hGO y ((dJo.subset hy).1)
    obtain ⟨T, hxT, hTS, hTO, _⟩ := rnA
      G' psi lambda w z hpw hpz hlz hN' hS' hO' x.val gcQ
    exact ⟨T, hxT, hTS, hTO⟩
  exact ⟨hSF, hSc, hOc, hcover, lW, hcompact, hne, hlocal⟩
theorem abVo
    {ι : Type*} (e : ι → OpenPartialHomeomorph X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) =
      (wQ phi u v ∩ frontier R) ∪
        (v7 phi theta ∪ v7 phi theta'))
    (hdis : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : OpenPartialHomeomorph X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ hSF : v7 phi theta ⊆ frontier (wQ phi u v),
      ∀ x : v7 phi theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSF) x) := by
  classical
  let : TopologicalSpace.MetrizableSpace
      ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let N := wQ phi u v
  let S0 := v7 phi theta
  let S1 := v7 phi theta'
  let S : Set (frontier N) := Subtype.val ⁻¹' S0
  let O : Set (frontier N) := Subtype.val ⁻¹' ((N ∩ frontier R) ∪ S1)
  obtain ⟨hSF, hSc, hOc, hcover, lW, hcompact, hne, hlocal⟩ :=
    m8c e phi F he cW hdis aij
  let d0b : ↥(S ∩ O) ≃ₜ ↥(S0 ∩ frontier R) :=
    { toFun := fun x => ⟨x.val.val, (lW x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, hSF x.property.1⟩, (lW _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hpi (x : ↥(S ∩ O)) : Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (S ∩ O)) x) := by
    let r : C(↥(S ∩ O), ↥(S0 ∩ frontier R)) := ⟨d0b, d0b.continuous⟩
    have hr : Function.Injective (FundamentalGroup.map r x) :=
      FundamentalGroup.dJ2 r
        ⟨d0b.symm, d0b.symm.continuous⟩ d0b.symm_apply_apply x
    intro a b hab
    apply hr
    apply abVp phi theta F (d0b x)
    let j : C(frontier N, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let jR : C(↥(S0 ∩ frontier R), X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hc := FundamentalGroup.map_comp_apply r jR x
    have h := congrArg (FundamentalGroup.map j (VanKampen.inclusion (S ∩ O) x)) hab
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
    exact (hc a).symm.trans (h.trans (hc b))
  have hSpi := abVr hSc hOc hcover hcompact hne hlocal hpi
    S (Or.inl rfl)
  let E : S0 ≃ₜ S :=
    { toFun := fun x => ⟨⟨x.val, hSF x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨hSF, ?_⟩
  intro x
  let gVW : C(S0, S) := ⟨E, E.continuous⟩
  have hEpi : Function.Injective (FundamentalGroup.map gVW x) :=
    FundamentalGroup.dJ2 gVW
      ⟨E.symm, E.symm.continuous⟩ E.symm_apply_apply x
  intro a b hab
  apply hEpi
  apply hSpi (E x)
  have hc := FundamentalGroup.map_comp_apply gVW (VanKampen.inclusion S) x
  exact (hc a).symm.trans (hab.trans (hc b))
end PoincareMT.aY.acr
end
