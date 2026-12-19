/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Separation.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PoincareCore.Part075
import PoincareCore.Part076
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContMDiffOn
local notation:max "Qc" => SimplyConnectedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiff
local notation:max "Qg" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
section Lift
variable (X : Type v) [Qd X] [Qe cZ X]
@[instance_reducible]
noncomputable def dfE :
    Qe cZ (ULift.{u} X) where
  atlas := Set.range (fun p : X =>
    (Homeomorph.toOpenPartialHomeomorph
      (Homeomorph.ulift : ULift.{u} X ≃ₜ X)).trans (chartAt cZ p))
  chartAt p := (Homeomorph.toOpenPartialHomeomorph
    (Homeomorph.ulift : ULift.{u} X ≃ₜ X)).trans (chartAt cZ p.down)
  mem_chart_source p := by
    refine ⟨Set.mem_univ p, ?_⟩
    change p.down ∈ (chartAt cZ p.down).source
    exact mem_chart_source _ p.down
  chart_mem_atlas p := ⟨p.down, rfl⟩
variable [IsManifold (𝓡 3) ∞ X]
theorem dHm :
    letI : Qe cZ (ULift.{u} X) := dfE X
    IsManifold (𝓡 3) ∞ (ULift.{u} X) := by
  letI : Qe cZ (ULift.{u} X) := dfE X
  apply isManifold_of_contDiffOn (𝓡 3) ∞ (ULift.{u} X)
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  have hc : Qb (𝓡 3) (𝓡 3) ∞ (chartAt cZ p')
      (chartAt cZ p').source := contMDiffOn_chart
  have hcs : Qb (𝓡 3) (𝓡 3) ∞ (chartAt cZ p).symm
      (chartAt cZ p).target := contMDiffOn_chart_symm
  simpa only [mfld_simps, Set.preimage_preimage, Function.comp_def,
    Homeomorph.apply_symm_apply] using (hc.comp' hcs).contDiffOn
attribute [local instance] dfE dHm
theorem dfG :
    Qf (𝓡 3) (𝓡 3) ∞ (ULift.down : ULift.{u} X → X) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
theorem dfF :
    Qf (𝓡 3) (𝓡 3) ∞ (ULift.up : X → ULift.{u} X) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
end Lift
attribute [local instance] dfE dHm
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def aqG : l5.{u} := by
  letI : MeasurableSpace (ULift.{u} vG) := borel (ULift.{u} vG)
  exact {
    carrier := ULift.{u} vG
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := dfE vG
    isManifold := dHm vG
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology }
noncomputable def aQM : l5.{u} := by
  letI : MeasurableSpace (ULift.{u} cZ) := borel (ULift.{u} cZ)
  exact {
    carrier := ULift.{u} cZ
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := dfE cZ
    isManifold := dHm cZ
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology }
theorem qHX (p : vG) :
    Qb (𝓡 3) (𝓡 3) ∞ (stereographic' 3 p) ({p}ᶜ : Set vG) := by
  have bIQ : stereographic' 3 p ∈ atlas cZ vG := ⟨p, rfl⟩
  have hmax : stereographic' 3 p ∈ IsManifold.maximalAtlas (𝓡 3) ∞ vG :=
    IsManifold.subset_maximalAtlas bIQ
  simpa only [stereographic'_source] using contMDiffOn_of_mem_maximalAtlas hmax
noncomputable def cDM (p x : aqG.{u}.carrier) :
    aQM.{u}.carrier := ULift.up (stereographic' 3 p.down x.down)
noncomputable def b2W (p : aqG.{u}.carrier)
    (y : aQM.{u}.carrier) : aqG.{u}.carrier :=
  ULift.up (blF p.down y.down)
theorem fse (p : aqG.{u}.carrier)
    (y : aQM.{u}.carrier) : b2W p y ≠ p := by
  have hm : blF p.down y.down ∈ (stereographic' 3 p.down).source :=
    (stereographic' 3 p.down).map_target (by simp)
  have hn : blF p.down y.down ≠ p.down := by
    simpa only [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using hm
  intro heq
  exact hn (congrArg ULift.down heq)
theorem gPW (p : aqG.{u}.carrier) :
    Set.LeftInvOn (b2W p) (cDM p)
      ({p}ᶜ : Set aqG.{u}.carrier) := by
  intro x hx
  have hn : x.down ≠ p.down := fun heq => hx (ULift.ext _ _ heq)
  apply ULift.ext
  change blF p.down (stereographic' 3 p.down x.down) = x.down
  exact (stereographic' 3 p.down).left_inv (by
    simpa only [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using hn)
theorem eZL (p : aqG.{u}.carrier) :
    Set.LeftInvOn (cDM p) (b2W p)
      (Set.univ : Set aQM.{u}.carrier) := by
  intro y _
  apply ULift.ext
  change stereographic' 3 p.down (blF p.down y.down) = y.down
  exact (stereographic' 3 p.down).right_inv (by simp)
theorem aada (p : aqG.{u}.carrier) :
    cDM p '' ({p}ᶜ : Set aqG.{u}.carrier) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro y hy
  exact ⟨b2W p y, fse p y,
    eZL p hy⟩
theorem aadb (p : aqG.{u}.carrier) :
    b2W p '' (Set.univ : Set aQM.{u}.carrier) = {p}ᶜ := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, _, rfl⟩
    exact fse p y
  · intro x hx
    exact ⟨cDM p x, Set.mem_univ _, gPW p hx⟩
theorem mAE (p : aqG.{u}.carrier) :
    Qb (𝓡 3) (𝓡 3) ∞ (cDM p)
      ({p}ᶜ : Set aqG.{u}.carrier) := by
  have hs := (qHX p.down).comp
    (dfG vG).contMDiffOn
    (show Set.MapsTo (ULift.down : aqG.{u}.carrier → vG)
      {p}ᶜ {p.down}ᶜ from fun x hx heq => hx (ULift.ext _ _ heq))
  exact (dfF cZ).comp_contMDiffOn hs
theorem mAD (p : aqG.{u}.carrier) :
    Qf (𝓡 3) (𝓡 3) ∞ (b2W p) :=
  (dfF vG).comp
    ((efG p.down).contMDiff.comp
      (dfG cZ))
noncomputable def qGp (p : aqG.{u}.carrier) :
    ak4 aqG.{u} aQM.{u} {p}ᶜ Set.univ where
  map := cDM p
  inverse := b2W p
  aoi := aada p
  axZ := aadb p
  tA := gPW p
  z7 := eZL p
  agA := mAE p
  yF := (mAD p).contMDiffOn
end PoincareMT.M38
end
section
open Set Metric
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
namespace ak4
def toHomeomorph {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
    (e : ak4 A B U V) : U ≃ₜ V :=
  Homeomorph.gPr e.map e.inverse U V e.agA.continuousOn
    e.yF.continuousOn
    (fun _ hx => e.aoi.subset (mem_image_of_mem _ hx))
    (fun _ hy => e.axZ.subset (mem_image_of_mem _ hy))
    e.tA e.z7
end ak4
namespace eah
theorem qCQ : Qc aZ :=
  Poincare.Topology.c2N (by simp)
theorem jKA (a b : ℝ) (hab : a < b) :
    Qc (aZ × Ioo a b) := by
  let : Qc aZ := qCQ
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  exact gCz _ _
theorem myp (a b : ℝ) (hab : a < b) :
    IsSimplyConnected (univ ×ˢ Ioo a b : Set e8) := by
  let : Qc (aZ × Ioo a b) :=
    jKA a b hab
  exact ((Homeomorph.Set.prod (univ : Set aZ) (Ioo a b)).trans
    ((Homeomorph.Set.univ aZ).prodCongr
      (Homeomorph.refl _))).toHomotopyEquiv.simplyConnectedSpace
def annulus : Set cZ := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
set_option backward.isDefEq.respectTransparency false in
noncomputable def etY : annulus ≃ₜ (aZ × Ioo (1 : ℝ) 2) := by
  let e := homeomorphUnitSphereProd (E := cZ)
  have hn (x : annulus) : x.1 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one x.2.1)
  refine {
    toFun := fun x => ((e ⟨x.1, hn x⟩).1, ⟨(e ⟨x.1, hn x⟩).2.1, by
      simpa only [e, homeomorphUnitSphereProd_apply_snd_coe, mem_Ioo, annulus,
        mem_ofPred_eq] using x.2⟩)
    invFun := fun y => ⟨(e.symm (y.1, ⟨y.2.1, lt_trans zero_lt_one y.2.2.1⟩)).1, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · change 1 < ‖y.2.1 • y.1.1‖ ∧ ‖y.2.1 • y.1.1‖ < 2
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one y.2.2.1),
      mem_sphere_zero_iff_norm.mp y.1.2, mul_one, mem_Ioo] using y.2.2
  · intro x
    apply Subtype.ext
    change (e.symm (e ⟨x.1, hn x⟩)).1 = x.1
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, hn x⟩)
  · intro y
    have h := e.apply_symm_apply (y.1, ⟨y.2.1, lt_trans zero_lt_one y.2.2.1⟩)
    apply Prod.ext
    · change (e (e.symm (y.1, ⟨y.2.1, _⟩))).1 = y.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      exact congrArg (fun z => z.2.1) h
  · exact (e.continuous.comp (continuous_subtype_val.subtype_mk hn)).fst.prodMk
      ((continuous_subtype_val.comp
        (e.continuous.comp (continuous_subtype_val.subtype_mk hn)).snd).subtype_mk _)
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _
theorem z3Y : IsSimplyConnected annulus := by
  let : Qc (aZ × Ioo (1 : ℝ) 2) :=
    jKA 1 2 (by norm_num)
  exact etY.toHomotopyEquiv.simplyConnectedSpace
end eah
namespace ahm
variable {A : l5.{u}} (B : ahm A)
def eAT : Set A.carrier := B.map '' ball 0 2
def z3Z : ball (0 : cZ) 2 ≃ₜ B.eAT :=
  Homeomorph.gPr B.map B.inverse _ _ B.agA.continuousOn
    B.yF.continuousOn (fun _ hx => mem_image_of_mem _ hx)
    (by rintro _ ⟨x, hx, rfl⟩; simpa only [B.tA hx] using hx)
    B.tA B.z7
theorem myr : IsOpen B.eAT := by
  have hrange : range (fun x : ball (0 : cZ) 2 => B.map x.1) = B.eAT := by
    ext y
    simp [eAT]
  exact hrange ▸ B.open_embedding.isOpen_range
theorem efy : IsClosed B.closedBall :=
  ((isCompact_closedBall (0 : cZ) 1).image_of_continuousOn
    (B.agA.continuousOn.mono (closedBall_subset_ball (by norm_num)))).isClosed
theorem z30 : B.closedBallᶜ ∪ B.eAT = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ B.closedBall
  · right
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_image_of_mem _ (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hy)
  · exact Or.inl hx
theorem j9p {x : cZ} (hx : x ∈ ball 0 2) :
    B.map x ∈ B.closedBallᶜ ↔ 1 < ‖x‖ := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨x, mem_closedBall_zero_iff.mpr (le_of_not_gt hn), rfl⟩
  · intro h ⟨y, hy, heq⟩
    have hy2 : y ∈ ball (0 : cZ) 2 := closedBall_subset_ball (by norm_num) hy
    have hxy : y = x := B.tA.injOn hy2 hx heq
    subst y
    exact (not_le_of_gt h) (mem_closedBall_zero_iff.mp hy)
theorem dWX (z : aZ) {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    B.map (r • z.1) ∈ B.closedBallᶜ := by
  have hn : ‖r • z.1‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr.1),
      mem_sphere_zero_iff_norm.mp z.2, mul_one]
  apply (B.j9p (mem_ball_zero_iff.mpr (by simpa only [hn] using hr.2))).mpr
  simpa only [hn] using hr.1
theorem qCR : B.map '' eah.annulus = B.closedBallᶜ ∩ B.eAT := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy2 : y ∈ ball (0 : cZ) 2 := mem_ball_zero_iff.mpr hy.2
    exact ⟨(B.j9p hy2).mpr hy.1, mem_image_of_mem _ hy2⟩
  · rintro ⟨h, y, hy, rfl⟩
    exact ⟨y, ⟨(B.j9p hy).mp h, mem_ball_zero_iff.mp hy⟩, rfl⟩
theorem z31 : IsSimplyConnected (B.closedBallᶜ ∩ B.eAT) := by
  let e : eah.annulus ≃ₜ (B.closedBallᶜ ∩ B.eAT : Set A.carrier) :=
    Homeomorph.gPr B.map B.inverse _ _
      (B.agA.continuousOn.mono (fun x hx => mem_ball_zero_iff.mpr hx.2))
      (B.yF.continuousOn.mono inter_subset_right)
      (fun x hx => B.qCR ▸ mem_image_of_mem _ hx)
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := B.qCR.symm ▸ hy
        simpa only [B.tA (mem_ball_zero_iff.mpr hx.2)] using hx)
      (fun x hx => B.tA (mem_ball_zero_iff.mpr hx.2))
      (fun y hy => B.z7 hy.2)
  let : Qc eah.annulus :=
    eah.z3Y
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace
theorem z32 : IsSimplyConnected B.eAT := by
  let : ContractibleSpace (ball (0 : cZ) 2) :=
    (convex_ball (0 : cZ) 2).contractibleSpace (nonempty_ball.mpr (by norm_num))
  exact B.z3Z.symm.toHomotopyEquiv.simplyConnectedSpace
end ahm
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def l5.opens (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) : l5.{u} where
  carrier := U
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
theorem l5.z4Y (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) :
    Qf (𝓡 3) (𝓡 3) ∞
      (fun x : (A.opens U).carrier => x.val) :=
  contMDiff_subtype_val
instance l5.locallyConnectedSpace (A : l5.{u}) :
    LocallyConnectedSpace A.carrier :=
  ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) A.carrier
noncomputable def ak4.qC3
    {A B : l5.{u}} {V : Set B.carrier}
    (E : ak4 A B Set.univ V)
    (U : TopologicalSpace.Opens B.carrier) (hVU : V ⊆ U) :
    ak4 A (B.opens U) Set.univ (Subtype.val ⁻¹' V) where
  map := fun x => ⟨E.map x, hVU (E.aoi.subset
    (Set.mem_image_of_mem _ (Set.mem_univ x)))⟩
  inverse := fun x => E.inverse x.val
  aoi := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact E.aoi.subset (Set.mem_image_of_mem _ (Set.mem_univ x))
    · intro hy
      obtain ⟨x, hx, heq⟩ := E.aoi.symm.subset hy
      exact ⟨x, hx, Subtype.ext heq⟩
  axZ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x hx
    refine ⟨⟨E.map x, hVU (E.aoi.subset (Set.mem_image_of_mem _ hx))⟩,
      E.aoi.subset (Set.mem_image_of_mem _ hx), E.tA hx⟩
  tA := E.tA
  z7 := by
    intro x hx
    exact Subtype.ext (E.z7 hx)
  agA := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ Set.univ x).mp
    exact E.agA x hx
  yF := E.yF.comp contMDiff_subtype_val.contMDiffOn
    (fun _ hx => hx)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
open Topology
universe u
namespace PoincareMT
variable {P Q : l5.{u}}
noncomputable abbrev l5.sum (P Q : l5.{u}) :
    l5.{u} where
  carrier := P.carrier ⊕ Q.carrier
  topologicalSpace := inferInstance
  measurableSpace := borel (P.carrier ⊕ Q.carrier)
  borelSpace := @BorelSpace.mk _ inferInstance (borel _) rfl
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := {
    toT0Space := inferInstance
    toRegularSpace := RegularSpace.of_exists_mem_nhds_isClosed_subset (fun x s hs => by
      cases x with
      | inl x =>
          have hs' : (Sum.inl ⁻¹' s : Set P.carrier) ∈ 𝓝 x :=
            continuous_inl.continuousAt.preimage_mem_nhds hs
          obtain ⟨t, ht, htc, hts⟩ :=
            exists_mem_nhds_isClosed_subset hs'
          refine ⟨Sum.inl '' t, ?_, IsClosedEmbedding.inl.isClosed_iff_image_isClosed.mp htc, ?_⟩
          · exact IsOpenEmbedding.inl.image_mem_nhds.mpr ht
          · exact Set.image_subset_iff.mpr hts
      | inr x =>
          have hs' : (Sum.inr ⁻¹' s : Set Q.carrier) ∈ 𝓝 x :=
            continuous_inr.continuousAt.preimage_mem_nhds hs
          obtain ⟨t, ht, htc, hts⟩ :=
            exists_mem_nhds_isClosed_subset hs'
          refine ⟨Sum.inr '' t, ?_, IsClosedEmbedding.inr.isClosed_iff_image_isClosed.mp htc, ?_⟩
          · exact IsOpenEmbedding.inr.image_mem_nhds.mpr ht
          · exact Set.image_subset_iff.mpr hts
      ) }
  abd := inferInstance
section z4Z
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Qd H] {J : ModelWithCorners ℝ E H}
  [Qd X] [Qe H X]
theorem j9t {f : P.carrier → X} (g : Q.carrier → X)
    {U : Set P.carrier} (hf : Qb (𝓡 3) J ∞ f U) :
    Qb (𝓡 3) J ∞ (Sum.elim f g : (P.sum Q).carrier → X) (Sum.inl '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  let r : (P.sum Q).carrier → P.carrier := Sum.elim id (fun _ => x)
  have hr : Qf (𝓡 3) (𝓡 3) ∞ r :=
    contMDiff_id.sumElim contMDiff_const
  have hfr : Qb (𝓡 3) J ∞ (f ∘ r) (Sum.inl '' U) :=
    hf.comp hr.contMDiffOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  apply (hfr (Sum.inl x) (Set.mem_image_of_mem _ hx)).congr
  · rintro _ ⟨y, _, rfl⟩
    rfl
  · rfl
theorem qDc (f : P.carrier → X) {g : Q.carrier → X}
    {U : Set Q.carrier} (hg : Qb (𝓡 3) J ∞ g U) :
    Qb (𝓡 3) J ∞ (Sum.elim f g : (P.sum Q).carrier → X) (Sum.inr '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  let r : (P.sum Q).carrier → Q.carrier := Sum.elim (fun _ => x) id
  have hr : Qf (𝓡 3) (𝓡 3) ∞ r :=
    contMDiff_const.sumElim contMDiff_id
  have hgr : Qb (𝓡 3) J ∞ (g ∘ r) (Sum.inr '' U) :=
    hg.comp hr.contMDiffOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  apply (hgr (Sum.inr x) (Set.mem_image_of_mem _ hx)).congr
  · rintro _ ⟨y, _, rfl⟩
    rfl
  · rfl
theorem qDd {f : P.carrier → X} {g : Q.carrier → X}
    {U : Set P.carrier} {V : Set Q.carrier}
    (hf : Qb (𝓡 3) J ∞ f U) (hg : Qb (𝓡 3) J ∞ g V)
    (hU : IsOpen U) (hV : IsOpen V) :
    Qb (𝓡 3) J ∞ (Sum.elim f g : (P.sum Q).carrier → X)
      ((Sum.inl '' U) ∪ (Sum.inr '' V)) :=
  (j9t g hf).union_of_isOpen
    (qDc f hg) (isOpenMap_inl U hU) (isOpenMap_inr V hV)
end z4Z
namespace ak4
variable {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
noncomputable def sumInl (E : ak4 A B U V)
    (Z : l5.{u}) (a : A.carrier) :
    ak4 A (B.sum Z) U (Sum.inl '' V) where
  map := Sum.inl ∘ E.map
  inverse := Sum.elim E.inverse (fun _ => a)
  aoi := by rw [Set.image_comp, E.aoi]
  axZ := by
    rw [Set.image_image]
    exact E.axZ
  tA := by
    intro x hx
    exact E.tA hx
  z7 := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inl (E.z7 hx)
  agA := ContMDiff.inl.comp_contMDiffOn E.agA
  yF := j9t _ E.yF
noncomputable def sumInr (E : ak4 A B U V)
    (Z : l5.{u}) (a : A.carrier) :
    ak4 A (Z.sum B) U (Sum.inr '' V) where
  map := Sum.inr ∘ E.map
  inverse := Sum.elim (fun _ => a) E.inverse
  aoi := by rw [Set.image_comp, E.aoi]
  axZ := by
    rw [Set.image_image]
    exact E.axZ
  tA := by
    intro x hx
    exact E.tA hx
  z7 := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inr (E.z7 hx)
  agA := ContMDiff.inr.comp_contMDiffOn E.agA
  yF := qDc _ E.yF
end ak4
noncomputable def ak4.sumRight
    {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V) (Z : l5.{u})
    (hU : IsOpen U) (hV : IsOpen V) :
    ak4 (A.sum Z) (B.sum Z)
      ((Sum.inl '' U) ∪ Set.range Sum.inr)
      ((Sum.inl '' V) ∪ Set.range Sum.inr) where
  map := Sum.elim (Sum.inl ∘ E.map) Sum.inr
  inverse := Sum.elim (Sum.inl ∘ E.inverse) Sum.inr
  aoi := by
    ext x
    cases x <;> simp [← E.aoi, Set.mem_image, Set.mem_range]
  axZ := by
    ext x
    cases x <;> simp [← E.axZ, Set.mem_image, Set.mem_range]
  tA := by
    rintro x (hx | hx)
    · rcases hx with ⟨y, hy, rfl⟩
      exact congrArg Sum.inl (E.tA hy)
    · rcases hx with ⟨y, rfl⟩
      rfl
  z7 := by
    rintro x (hx | hx)
    · rcases hx with ⟨y, hy, rfl⟩
      exact congrArg Sum.inl (E.z7 hy)
    · rcases hx with ⟨y, rfl⟩
      rfl
  agA := by
    simpa only [Set.image_univ] using
      qDd
        (ContMDiff.inl.comp_contMDiffOn E.agA)
        (ContMDiff.inr.contMDiffOn (s := Set.univ)) hU isOpen_univ
  yF := by
    simpa only [Set.image_univ] using
      qDd
        (ContMDiff.inl.comp_contMDiffOn E.yF)
        (ContMDiff.inr.contMDiffOn (s := Set.univ)) hV isOpen_univ
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace aAF
variable {n : ℕ} {pieces : Fin n → l5.{u}}
  {A B : l5.{u}}
theorem myv (D : aAF pieces A) (x : A.carrier) :
    ∃! i, x ∈ D.region i := by
  have hx : x ∈ ⋃ i, D.region i := D.cover.symm ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (D.pairwise_disjoint j i hji) hj hi
noncomputable def eZt (D : aAF pieces A) (x : A.carrier) : Fin n :=
  (D.myv x).choose
theorem qC0 (D : aAF pieces A) (x : A.carrier) :
    x ∈ D.region (D.eZt x) :=
  (D.myv x).choose_spec.1
theorem z4n (D : aAF pieces A) {x : A.carrier}
    {i : Fin n} (hx : x ∈ D.region i) : D.eZt x = i :=
  ((D.myv x).choose_spec.2 i hx).symm
noncomputable def f4B (D : aAF pieces A)
    (E : aAF pieces B) (x : A.carrier) : B.carrier :=
  (E.identify (D.eZt x)).map ((D.identify (D.eZt x)).inverse x)
theorem j9q (D : aAF pieces A)
    (E : aAF pieces B) {x : A.carrier} {i : Fin n}
    (hx : x ∈ D.region i) :
    D.f4B E x = (E.identify i).map ((D.identify i).inverse x) := by
  obtain rfl := D.z4n hx
  rfl
theorem z4o (D : aAF pieces A)
    (E : aAF pieces B) {x : A.carrier} {i : Fin n}
    (hx : x ∈ D.region i) : D.f4B E x ∈ E.region i := by
  rw [D.j9q E hx]
  exact (E.identify i).aoi.subset (Set.mem_image_of_mem _ (Set.mem_univ _))
theorem qC1 (D : aAF pieces A)
    (E : aAF pieces B) :
    Function.LeftInverse (E.f4B D) (D.f4B E) := by
  intro x
  have hx := D.qC0 x
  rw [E.j9q D (D.z4o E hx), D.j9q E hx,
    (E.identify _).tA (Set.mem_univ _), (D.identify _).z7 hx]
theorem qC2 (D : aAF pieces A)
    (E : aAF pieces B) :
    Qf (𝓡 3) (𝓡 3) ∞ (D.f4B E) := by
  apply contMDiff_of_locally_contMDiffOn
  intro x
  let i := D.eZt x
  refine ⟨D.region i, D.aKS i, D.qC0 x, ?_⟩
  have h := (E.identify i).agA.comp (D.identify i).yF
    (fun _ _ => Set.mem_univ _)
  exact h.congr (fun y hy => D.j9q E hy)
noncomputable def diffeomorph (D : aAF pieces A)
    (E : aAF pieces B) :
    Diffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞ where
  toFun := D.f4B E
  invFun := E.f4B D
  left_inv := D.qC1 E
  right_inv := E.qC1 D
  contMDiff_toFun := D.qC2 E
  contMDiff_invFun := E.qC2 D
end aAF
end PoincareMT
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
noncomputable def bDK (q0 : aZ) (x : cZ) :
    aZ := by
  classical
  exact if h : x = 0 then q0 else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
theorem myw (q0 : aZ) {x : cZ}
    (hx : x ≠ 0) : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (bDK q0) x := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  let U : TopologicalSpace.Opens cZ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hne (y : U) : (y : cZ) ≠ 0 := y.2
  have hn : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : U => ‖(y : cZ)‖) :=
    fun y => ((contDiffAt_norm ℝ (hne y)).contMDiffAt).comp y contMDiff_subtype_val.contMDiffAt
  have hf : Qf (𝓡 3) (𝓡 3) ∞
      (fun y : U => ‖(y : cZ)‖⁻¹ • (y : cZ)) :=
    (hn.inv₀ (fun y => norm_ne_zero_iff.mpr (hne y))).smul contMDiff_subtype_val
  have hunit (y : U) : ‖(y : cZ)‖⁻¹ • (y : cZ) ∈
      sphere (0 : cZ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne y))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne y))]
  have hdir : Qf (𝓡 3) (𝓡 2) ∞
      (fun y : U => bDK q0 (y : cZ)) := by
    have heq (y : U) : bDK q0 (y : cZ) =
        ⟨‖(y : cZ)‖⁻¹ • (y : cZ), hunit y⟩ := by
      simp only [bDK, dif_neg (hne y)]
    simp_rw [heq]
    exact hf.codRestrict_sphere hunit
  exact (contMDiffAt_subtype_iff (U := U) (f := bDK q0) (x := ⟨x, hx⟩)).mp
    hdir.contMDiffAt
theorem j9x (q0 q : aZ) {r : ℝ} (hr : 0 < r) :
    bDK q0 (r • q.1) = q := by
  have bHB : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hn : ‖r • q.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, bHB, mul_one]
  have hne : r • q.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  apply Subtype.ext
  simp only [bDK, dif_neg hne]
  rw [hn, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aAF
variable {n m : ℕ} {pieces : Fin n → l5.{u}}
  {sides : Fin m → l5.{u}} {A : l5.{u}}
  (D : aAF pieces A)
theorem qDo {K : Set A.carrier}
    (hK : IsConnected K) : ∃! i : Fin n, K ⊆ D.region i := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have bci : x ∈ ⋃ i, D.region i := D.cover.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp bci
  have hsub : K ⊆ D.region i := hK.isPreconnected.subset_isClopen
    ⟨D.by2 i, D.aKS i⟩ ⟨x, hx, hi⟩
  refine ⟨i, hsub, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (D.pairwise_disjoint j i hji) (hj hx) hi
theorem fU8 (i : Fin n)
    (hi : IsPreconnected (univ : Set (pieces i).carrier)) :
    IsPreconnected (D.region i) := by
  rw [← (D.identify i).aoi]
  exact hi.image _ (D.identify i).agA.continuousOn
theorem z5f
    (E : aAF sides A) (j : Fin m)
    (B : ahm (sides j)) :
    ∃! i : Fin n,
      (E.identify j).map '' (B.map '' ball (0 : cZ) 2) ⊆ D.region i := by
  apply D.qDo
  have hball : IsConnected (ball (0 : cZ) 2) :=
    (convex_ball (0 : cZ) 2).isConnected
      (nonempty_ball.mpr (by norm_num))
  exact (hball.image B.map B.agA.continuousOn).image _
    ((E.identify j).agA.continuousOn.mono (subset_univ _))
theorem z5g
    (E : aAF sides A) {i : Fin n} {j : Fin m}
    (hi : IsPreconnected (univ : Set (pieces i).carrier))
    (x : (sides j).carrier) (hx : (E.identify j).map x ∈ D.region i) :
    D.region i ⊆ E.region j := by
  apply (D.fU8 i hi).subset_isClopen
    ⟨E.by2 j, E.aKS j⟩
  refine ⟨(E.identify j).map x, hx, ?_⟩
  exact (E.identify j).aoi.subset (mem_image_of_mem _ (mem_univ x))
theorem myA
    (E : aAF sides A) {i : Fin n} {j : Fin m}
    (B : ahm (sides j))
    (hi : (E.identify j).map '' (B.map '' ball (0 : cZ) 2) ⊆ D.region i) :
    (E.identify j).map '' B.closedBall ⊆ D.region i := by
  apply Subset.trans (image_mono (image_mono ?_)) hi
  exact closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)
theorem qDp
    (E : aAF sides A)
    (aiE : ∀ i, IsPreconnected (univ : Set (pieces i).carrier))
    (j : Fin m) (B : ahm (sides j)) :
    ∃ i : Fin n,
      (E.identify j).map '' (B.map '' ball (0 : cZ) 2) ⊆ D.region i ∧
      (E.identify j).map '' B.closedBall ⊆ D.region i ∧
      D.region i ⊆ E.region j := by
  obtain ⟨i, hi, _⟩ := D.z5f E j B
  refine ⟨i, hi, D.myA E B hi, ?_⟩
  apply D.z5g E (aiE i) (B.map 0)
  apply hi
  exact mem_image_of_mem _ (mem_image_of_mem _ (by simp))
end PoincareMT.aAF
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
open Set
universe u
namespace PoincareMT
noncomputable def mCC : Circle ≃ₜ auS where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.1,
    mem_sphere_zero_iff_norm.mpr (by
      rw [LinearIsometryEquiv.norm_map, z.norm_coe])⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z,
    mem_sphere_zero_iff_norm.mpr (by
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.property)⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => mem_sphere_zero_iff_norm.mpr (by
        simp only [Function.comp_apply]
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.property))
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => mem_sphere_zero_iff_norm.mpr (by
        change ‖Complex.orthonormalBasisOneI.repr.symm z.1‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.property))
theorem aakm :
    IsCoveringMap (mCC ∘ Circle.exp) := by
  exact Circle.isCoveringMap_exp.homeomorph_comp mCC
private noncomputable def aYj.mCD
    {C : l5.{u}} (B : aYj C)
    {U : Set auS} (hU : IsOpen U)
    (f : C.carrier → aZ × auS)
    (g : aZ × auS → C.carrier)
    (himage : f '' (B.projection ⁻¹' U) = Set.univ ×ˢ U)
    (hleft : Set.LeftInvOn g f (B.projection ⁻¹' U))
    (hright : Set.LeftInvOn f g (Set.univ ×ˢ U))
    (hsmooth : Qb (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ f
      (B.projection ⁻¹' U))
    (eKz : Qb ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g
      (Set.univ ×ˢ U)) :
    Qg C.carrier (aZ × auS) := by
  let e : PartialEquiv C.carrier (aZ × auS) :=
    { toFun := f
      invFun := g
      source := B.projection ⁻¹' U
      target := Set.univ ×ˢ U
      map_source' := by
        intro x hx
        rw [← himage]
        exact ⟨x, hx, rfl⟩
      map_target' := by
        intro z hz
        rw [← himage] at hz
        obtain ⟨x, hx, hxf⟩ := hz
        rw [← hxf, hleft hx]
        exact hx
      left_inv' := by
        intro x hx
        exact hleft hx
      right_inv' := by
        intro z hz
        exact hright hz }
  exact
    { toPartialEquiv := e
      continuousOn_toFun := hsmooth.continuousOn
      continuousOn_invFun := eKz.continuousOn
      open_source := hU.preimage B.cSw
      open_target := isOpen_univ.prod hU }
private theorem aYj.aakn
    {C : l5.{u}} (B : aYj C) :
    IsOpenMap B.projection := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxs, hxy⟩ := hy
  obtain ⟨U, hU, hyU, f, g, himage, hleft, hright, hsmooth, eKz, r8⟩ :=
    B.dTl y
  let V : Set C.carrier := s ∩ B.projection ⁻¹' U
  have hV : IsOpen V := hs.inter (hU.preimage B.cSw)
  have asj : V ⊆ B.projection ⁻¹' U := inter_subset_right
  let e := B.mCD hU f g himage hleft hright hsmooth eKz
  have e9A : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV asj
  have aako : B.projection '' V =
      Prod.snd '' (e '' V) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      exact r8 x hx.2
    · rintro ⟨z, ⟨x, hx, hxe⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [← hxe]
      exact (r8 x hx.2).symm
  have hopen : IsOpen (B.projection '' V) := by
    rw [aako]
    exact isOpenMap_snd _ e9A
  apply Filter.mem_of_superset (hopen.mem_nhds ?_) (image_mono inter_subset_left)
  refine ⟨x, ⟨hxs, ?_⟩, hxy⟩
  change B.projection x ∈ U
  rw [hxy]
  exact hyU
theorem aYj.aakk
    {C : l5.{u}} (B : aYj C)
    (hc : IsCompact (Set.univ : Set C.carrier)) :
    ¬ Qc C.carrier := by
  intro hsc
  let q : ℝ → auS := mCC ∘ Circle.exp
  have hq : IsCoveringMap q := aakm
  let : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) C.carrier
  let : Qc C.carrier := hsc
  obtain ⟨x₀, hx₀⟩ := B.dGF (q 0)
  obtain ⟨L, hL, _⟩ := hq.existsUnique_continuousMap_lifts
    ⟨B.projection, B.cSw⟩ x₀ 0 hx₀.symm
  have hLq (x : C.carrier) : q (L x) = B.projection x := by
    exact congrFun hL.2 x
  let R : Set ℝ := Set.range L
  have eqQ : IsCompact R := by
    simpa only [Set.image_univ] using hc.image L.continuous
  have mA7 : R.Nonempty := ⟨L x₀, ⟨x₀, rfl⟩⟩
  have czw : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨x, rfl⟩ := ht
    obtain ⟨e, he, hqe⟩ := hq.isLocalHomeomorph (L x)
    let W : Set C.carrier := L ⁻¹' e.source
    have hW : IsOpen W := e.open_source.preimage L.continuous
    have hpW : IsOpen (B.projection '' W) := B.aakn W hW
    have hV : IsOpen (e.source ∩ q ⁻¹' (B.projection '' W)) :=
      e.open_source.inter (hpW.preimage hq.continuous)
    have hxV : L x ∈ e.source ∩ q ⁻¹' (B.projection '' W) :=
      ⟨he, ⟨x, he, (hLq x).symm⟩⟩
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    rintro t ⟨j7E, y, hyW, hyt⟩
    refine ⟨y, e.injOn hyW j7E ?_⟩
    rw [← hqe, hLq y, hyt]
  have bYx : IsClosed R := eqQ.isClosed
  have hclopen : IsClopen R := ⟨bYx, czw⟩
  have mCE : R = Set.univ := IsClopen.eq_univ hclopen mA7
  have aakp : CompactSpace ℝ := isCompact_univ_iff.mp (mCE ▸ eqQ)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) aakp
end PoincareMT
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology.dfv
variable {N : Nat} {M : Type u} [Qd M]
  [Qe (Qa Real (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  {e : C(M, Qa Real (Fin N))} {epsilon : NNReal}
  (G : dfv e epsilon)
omit [T2Space M] in
theorem mxE (y : Qa Real (Fin N))
    (hy : y ∈ Set.range (a3o G.bDI G.dHi)) :
    ‖y - e (b2S e y)‖ ≤ 2 * (N + 1 : Real) * G.h := by
  obtain ⟨s, hys⟩ := G.zY6 y hy
  obtain ⟨q, hq⟩ := s.property.2
  rw [← dist_eq_norm y (e (b2S e y))]
  exact (gPc e y q).trans
    ((dist_le_diam_of_mem (s.val.finite_toSet.isCompact_convexHull Real).isBounded
      hys hq).trans (G.geometry s s.property.1).2.1)
set_option maxHeartbeats 3000000 in
def zYV
    (hs : Qf (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (r : Real)
    (hc : ContinuousOn (b2S e) {y | infDist y (Set.range e) < r})
    (hnormal : ∀ (p : M) (v : Qa Real (Fin N)),
      v ∈ (aP3 e p)ᗮ → ‖v‖ < r →
        b2S e (e p + v) = p)
    (jg : 2 * (N + 1 : Real) * G.h < r)
    (kappa : NNReal) (aaS : kappa < 1)
    (aB6 :
      96 * (N + 1 : Real) ^ 2 * (epsilon : Real) / brC N (N - 4) *
        ((1 + (brC N (N - 4) /
          (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)))⁻¹) ^ 4 - 1) ≤
            (kappa : Real)) :
    (aJm G.bDI).space ≃ₜ M := by
  let F := a3o G.bDI G.dHi
  let q : (aJm G.bDI).space → M := fun z => b2S e (F z)
  have iJ (z : (aJm G.bDI).space) :
      infDist (F z) (Set.range e) < r := by
    have h := infDist_le_dist_of_mem (x := F z) (s := Set.range e)
      (Set.mem_range_self (b2S e (F z)))
    rw [dist_eq_norm] at h
    exact (h.trans (G.mxE (F z) (Set.mem_range_self z))).trans_lt jg
  have hcont : Continuous q := hc.comp_continuous F.continuous iJ
  have qA1 (z : (aJm G.bDI).space) :
      (aP3 e (q z)).orthogonalProjectionOnto (F z - e (q z)) = 0 :=
    (aP3 e (q z)).orthogonalProjectionOnto_eq_zero_iff.mpr
      (qAX e hs (F z) (q z) (gPc e (F z)))
  have hinj : Function.Injective q := by
    intro z z' hq
    let p := q z
    obtain ⟨y0, _, _, _, huniq⟩ := G.qA2 p kappa aaS aB6
    obtain ⟨x, adH, hx, hFx⟩ := G.qAZ p (F z)
      (Set.mem_range_self z) (G.mxE (F z) (Set.mem_range_self z))
    have bpW : ‖F z' - e p‖ ≤ 2 * (N + 1 : Real) * G.h := by
      have h := G.mxE (F z') (Set.mem_range_self z')
      change ‖F z' - e (q z')‖ ≤ _ at h
      rw [← hq] at h
      exact h
    obtain ⟨x', mxF, hx', qA3⟩ := G.qAZ p (F z')
      (Set.mem_range_self z') bpW
    have hzero : (aP3 e p).orthogonalProjectionOnto
        (G.ch6 p x - e p) = 0 := by
      rw [hFx]
      exact qA1 z
    have hzero' : (aP3 e p).orthogonalProjectionOnto
        (G.ch6 p x' - e p) = 0 := by
      rw [qA3]
      have h := qA1 z'
      rw [← hq] at h
      exact h
    have hy := huniq x adH hx hzero
    have hy' := huniq x' mxF hx' hzero'
    rw [hFx] at hy
    rw [qA3] at hy'
    exact G.zY9 (hy.trans hy'.symm)
  have hsurj : Function.Surjective q := by
    intro p
    obtain ⟨y, hy, hdist, r8, _⟩ := G.qA2 p kappa aaS aB6
    obtain ⟨z, hz⟩ := G.zY5 p hy
    refine ⟨z, ?_⟩
    have hv : y - e p ∈ (aP3 e p)ᗮ :=
      (aP3 e p).orthogonalProjectionOnto_eq_zero_iff.mp r8
    have heq := hnormal p (y - e p) hv (hdist.trans_lt jg)
    change b2S e (F z) = p
    rw [hz]
    simpa only [add_sub_cancel] using heq
  letI : CompactSpace (aJm G.bDI).space :=
    isCompact_iff_compactSpace.mp j8W
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hinj, hsurj⟩) hcont
end Poincare.Topology.dfv
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.Euler
theorem tbM
    {M : Type*} [Qd M] [T2Space M]
    [Qe (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [ConnectedSpace M] {I : Type*} [Finite I]
    (face : I → auq M)
    (coordinates : I → Qg (Qa ℝ (Fin 2)) M)
    (basis : I → AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (o7 : ∀ i, (face i).carrier = coordinates i '' convexHull ℝ (range (basis i)))
    (fq : ∀ i k, ((face i).boundary k).map =
      coordinates i ∘ adz
        (basis i (k.succAbove 0)) (basis i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {coordinates i (basis i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (hcover : (⋃ i, (face i).carrier) = univ) :
    (Nat.card (ali coordinates basis) : ℤ) -
      Nat.card (aSA face) + Nat.card I ≤ 2 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : Fintype (aSA face) := Fintype.ofFinite _
  let : Fintype (ali coordinates basis) := Fintype.ofFinite _
  have : Nonempty I := by
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    obtain ⟨i, _⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ p)
    exact ⟨i⟩
  have : Nonempty (ali coordinates basis) :=
    ⟨crz coordinates basis (Classical.arbitrary I) 0⟩
  obtain ⟨adjacent, aDj, aJE⟩ := kQZ
    face coordinates basis hsource o7 fq hinj hinter cW hcover
  have ays := adKe face coordinates basis hsource o7
    hcover hinter adjacent aJE
  have rP := adKo face coordinates basis hsource fq hinj
  have dg9 := adKn
    (au9 face) (crz coordinates basis)
    (bx8 face coordinates basis) adjacent aJE rP
    (fun v => by
      obtain ⟨⟨i, k⟩, h⟩ := adKp coordinates basis v
      exact ⟨i, k, h⟩) ays
  have hcomp := adKm
    (au9 face) (crz coordinates basis)
    (bx8 face coordinates basis) adjacent
    (gpo face coordinates basis hsource fq)
    aDj aJE rP
  simpa only [Nat.card_eq_fintype_card] using
    PoincareMT.Surface.Combinatorial.Incidence.adKq
      (bx8 face coordinates basis) adjacent dg9 ays hcomp
end PoincareMT.Topology.Surface.Euler
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO
private noncomputable def g2w (i : Bool) : ℝ ≃L[ℝ] ℝ :=
  if i then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ
noncomputable def aey (c : ℝ × ℝ) (i : Bool × Bool) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ((g2w i.1).prodCongr (g2w i.2)).toHomeomorph.trans (Homeomorph.addRight c)
theorem awP (c q : ℝ × ℝ) (i : Bool × Bool) :
    aey c i q =
      ((if i.1 then q.1 else -q.1) + c.1, (if i.2 then q.2 else -q.2) + c.2) := by
  rcases i with ⟨i, j⟩
  cases i <;> cases j <;> rfl
theorem feY (c : ℝ × ℝ) (i : Bool × Bool) :
    aey c i 0 = c := by simp [awP]
theorem oF0 (c : ℝ × ℝ) (i : Bool × Bool) :
    ContDiff ℝ ∞ (aey c i) :=
  ((g2w i.1).prodCongr (g2w i.2)).contDiff.add contDiff_const
theorem oF1 (c : ℝ × ℝ) (i : Bool × Bool) :
    ContDiff ℝ ∞ (aey c i).symm :=
  ((g2w i.1).prodCongr (g2w i.2)).symm.contDiff.comp
    (contDiff_id.sub contDiff_const)
private theorem adLv (c w : ℝ) (i : Bool) :
    (fun x => (if i then x else -x) + c) '' Icc (0 : ℝ) w =
      dK9 c w i := by
  cases i <;> ext y <;> constructor
  · rintro ⟨x, hx, rfl⟩
    constructor <;> dsimp at * <;> linarith [hx.1, hx.2]
  · intro hy
    refine ⟨c - y, ⟨?_, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr hy.2
    · linarith [hy.1]
    · dsimp; ring
  · rintro ⟨x, hx, rfl⟩
    constructor <;> dsimp at * <;> linarith [hx.1, hx.2]
  · intro hy
    refine ⟨y - c, ⟨?_, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr hy.1
    · linarith [hy.2]
    · dsimp; ring
universe u
variable {M : Type u} [Qd M]
  [Qe (Qa ℝ (Fin 2)) M]
  {r : M → ℝ} {p : M}
variable (P : aeO r p)
theorem r2R (i : Bool × Bool) :
    aey P.center i '' (Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width) =
      P.ghD i := by
  simp only [awP, ghD]
  simpa only [adLv] using
    (prod_image_image_eq (s := Icc (0 : ℝ) P.width) (t := Icc (0 : ℝ) P.width)
      (m₁ := fun x => (if i.1 then x else -x) + P.center.1)
      (m₂ := fun x => (if i.2 then x else -x) + P.center.2)).symm
noncomputable def aBb (i : Bool × Bool) : Qg (ℝ × ℝ) M :=
  (aey P.center i).toOpenPartialHomeomorph.trans P.bxL
theorem dNZ (i : Bool × Bool) :
    Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width ⊆ (P.aBb i).source := by
  intro q hq
  refine ⟨mem_univ _, P.e61 i ?_⟩
  rw [← P.r2R i]
  exact mem_image_of_mem _ hq
theorem g2v (i : Bool × Bool) :
    P.aBb i '' (Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width) =
      P.a3F i := by
  calc
    _ = P.bxL '' (aey P.center i ''
        (Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width)) := (image_image _ _ _).symm
    _ = P.a3F i := congrArg (fun S => P.bxL '' S)
      (P.r2R i)
theorem c8m (i : Bool × Bool) : P.aBb i 0 = p := by
  change P.coordinates (m8.symm (aey P.center i 0)) = p
  rw [feY, ← P.bfG]
  exact P.coordinates.right_inv (P.dys
    (P.dK7 P.eld))
theorem kSj (i : Bool × Bool) :
    Qb 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (P.aBb i)
      (P.aBb i).source := by
  have hA : Qb 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (m8.symm ∘ aey P.center i)
      (P.aBb i).source := (m8.symm.contDiff.comp
        (oF0 P.center i)).contMDiff.contMDiffOn
  exact P.smooth.comp hA (fun _ hq => hq.2.2)
theorem adLw (i : Bool × Bool) :
    Qb (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (P.aBb i).symm
      (P.aBb i).target := by
  have hA := ((oF1 P.center i).comp
    m8.contDiff).contMDiff
  exact hA.comp_contMDiffOn (P.ce9.mono (fun _ hq => hq.1.1))
noncomputable def ghE (x : M) (i : Bool × Bool) :
    Qg (ℝ × ℝ) (Qa ℝ (Fin 2)) :=
  (P.aBb i).trans (chartAt (Qa ℝ (Fin 2)) x)
theorem adLx (x : M) (i : Bool × Bool)
    (lC : P.a3F i ⊆ (chartAt (Qa ℝ (Fin 2)) x).source) :
    Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width ⊆
      (P.ghE x i).source := by
  intro q hq
  refine ⟨P.dNZ i hq, lC ?_⟩
  rw [← P.g2v i]
  exact mem_image_of_mem _ hq
theorem adLy (x : M) (i : Bool × Bool) :
    P.ghE x i 0 = chartAt (Qa ℝ (Fin 2)) x p := by
  change chartAt (Qa ℝ (Fin 2)) x (P.aBb i 0) = _
  rw [P.c8m]
variable [IsManifold (𝓡 2) ∞ M]
theorem adLz (x : M) (i : Bool × Bool) :
    ContDiffOn ℝ ∞ (P.ghE x i) (P.ghE x i).source := by
  exact ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x)).comp
    ((P.kSj i).mono (fun _ hq => hq.1))
      (fun _ hq => hq.2)).contDiffOn
theorem adLA (x : M) (i : Bool × Bool) :
    ContDiffOn ℝ ∞ (P.ghE x i).symm
      (P.ghE x i).target := by
  exact ((P.adLw i).comp
    ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x)).mono (fun _ hq => hq.1))
      (fun _ hq => hq.2)).contDiffOn
end aeO
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qe (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
noncomputable def e63 (a : D.ajr) (t : ℝ) : Qa ℝ (Fin 2) :=
  bxc
    (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M) a.1.1) (D.radius a.1.1)
    ((a.1.2 : ℝ) * Real.pi)
    (D.cut a.1 a.2.castSucc + t * (D.cut a.1 a.2.succ - D.cut a.1 a.2.castSucc))
omit [T2Space M] in
theorem kAf (a : D.ajr) (t : ℝ) :
    (D.edge a.1 a.2).map t =
      (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M)).symm (D.e63 a t) :=
  D.r3S a.1 a.2 t
omit [T2Space M] in
theorem r3Z (a : D.ajr) : ContDiff ℝ ∞ (D.e63 a) :=
  adKH _ _ _ _ _
omit [T2Space M] in
theorem adNX (a : D.ajr) (t : ℝ) : deriv (D.e63 a) t ≠ 0 :=
  adKI _ (D.radius_pos a.1.1 a.1.1.property) _
    ((D.aof a.1).1 Fin.castSucc_lt_succ) t
omit [T2Space M] in
theorem adNY (a : D.ajr) : D.e63 a '' Icc (0 : ℝ) 1 ⊆
    (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M)).target := by
  rintro z ⟨t, _, rfl⟩
  exact D.closedBall_subset_target a.1.1 a.1.1.property (sphere_subset_closedBall
    (fAl _ (D.radius_pos a.1.1 a.1.1.property).le _ _))
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qe (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adQL {p : D.vertices}
    (P : aeO D.radius (p : M))
    (hlocal : ∀ q ∈ P.carrier,
      q ∈ acU D.centers D.radius ↔ q ∈ P.circles) :
    ∃ region : Bool × Bool → D.regions,
      (∀ i, P.ab0 i ⊆ connectedComponentIn
        (acU D.centers D.radius)ᶜ (region i)) ∧
      (∀ i, P.a3F i ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region i))) ∧
      (∀ i, (p : M) ∈ frontier (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region i))) ∧
      P.carrier ⊆ ⋃ i, closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region i)) := by
  have abY (i : Bool × Bool) :
      P.ab0 i ⊆ (acU D.centers D.radius)ᶜ := by
    intro q hq hK
    exact disjoint_left.mp (P.kzW i) hq
      ((hlocal q (P.i8D i (P.kzV i hq))).mp hK)
  choose q hq using fun i => (P.r2L i).nonempty
  choose region wD using fun i => D.kAb (q i) (abY i (hq i))
  have aus (i : Bool × Bool) : P.ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i) := by
    rw [← wD i]
    exact (P.r2L i).isConnected.isPreconnected.subset_connectedComponentIn
      (hq i) (abY i)
  have hclosed (i : Bool × Bool) : P.a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i)) := by
    rw [← P.r2O i]
    exact closure_mono (aus i)
  refine ⟨region, aus, hclosed, ?_, ?_⟩
  · intro i
    refine ⟨hclosed i (P.r2M i), ?_⟩
    intro hp
    exact connectedComponentIn_subset _ _ (interior_subset hp)
      (D.r47 p.property)
  · rw [← P.nxd]
    exact iUnion_mono hclosed
theorem adQj :
    ∃ (P : ∀ p : D.vertices, aeO D.radius (p : M))
      (region : D.vertices → Bool × Bool → D.regions),
      (∀ p, (P p).centers ⊆ (D.centers : Set M)) ∧
      (∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier) ∧
      (∀ (p : D.vertices) (a : D.ajr),
        (p : M) ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 →
        Disjoint (P p).carrier ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1)) ∧
      (∀ p q, q ∈ (P p).carrier →
        (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles)) ∧
      (∀ p i, (P p).ab0 i ⊆ connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i)) ∧
      (∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i))) ∧
      (∀ p i, (p : M) ∈ frontier (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i))) ∧
      (∀ p, (P p).carrier ⊆ ⋃ i, closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i))) := by
  obtain ⟨P, akf, hdisjoint, kO, hlocal⟩ := D.adQJ
  choose region aus hclosed cW hcover using
    fun p => D.adQL (P p) (hlocal p)
  exact ⟨P, region, akf, hdisjoint, kO, hlocal, aus, hclosed, cW, hcover⟩
end afO
end PoincareMT.Topology.Surface
end
