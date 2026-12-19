/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Convex.Contractible
import PoincareCore.Part355
import PoincareCore.Part356
import PoincareCore.Part358
import PoincareCore.Part357
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem pz5
    {M N : Type u} [Qb M] [Qb N]
    [ChartedSpace (Qd ℝ (Fin 3)) M]
    [ChartedSpace (Qd ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    {g : RiemannianMetric 3 M} (C : nJ g)
    (phi : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (fWv : closure C.carrier ⊆ phi.source) :
    phi '' C.aa4 = phi '' C.carrier ∩ frontier (phi '' C.j9.carrier) ∧
      phi '' C.aa4 ⊆
        closure (phi '' C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) := by
  have hU : C.carrier ⊆ phi.source := subset_closure.trans fWv
  have jl7 : phi.toOpenPartialHomeomorph.IsImage C.j9.carrier
      (phi '' C.j9.carrier) := by
    intro x hx
    constructor
    · rintro ⟨z, hz, heq⟩
      exact phi.toPartialEquiv.injOn (hU (C.aoh hz)) hx heq ▸ hz
    · intro hz
      exact mem_image_of_mem phi hz
  constructor
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := C.a87 ▸ hx
      exact ⟨⟨x, hx'.1, rfl⟩, (jl7.frontier (hU hx'.1)).mpr hx'.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, afW⟩
      refine ⟨x, ?_, rfl⟩
      rw [C.a87]
      exact ⟨hx, (jl7.frontier (hU hx)).mp afW⟩
  · have wD : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆ C.carrier :=
      fun _ hz => C.aoh hz.1
    have afe : Qf phi
        (closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2))) :=
      phi.contMDiffOn_toFun.continuousOn.mono ((closure_mono wD).trans fWv)
    exact (image_mono C.aUy).trans afe.image_closure
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g : RiemannianMetric 3 cZ} (C : ahQ g)
include C
theorem w4a (D : aO g) (q : aZ)
    {s : ℝ} (hs : 0 < s) :
    ∃ v : cZ, v ≠ 0 ∧ D.e4 (C.coordinate (q, s)) v v = 0 := by
  let p : cZ := wP.symm (0, s)
  let f := C.coordinate ∘ ak1 q
  let D0 := eUl 0 (by norm_num)
  let a : cZ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have ha : a ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ne_zero 2
  have hp : 0 < (wP p).2 := by
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using hs
  have heq : f p = C.coordinate (q, s) := by
    dsimp only [f, Function.comp_def, ak1, p]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    refine Prod.ext ?_ rfl
    change (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm 0 = q
    rw [← aLa q]
    exact (chartAt (Qd ℝ (Fin 2)) q).left_inv (mem_chart_source _ q)
  have iJ : ∀ᶠ z : cZ in 𝓝 p, 0 < (wP z).2 :=
    (continuous_snd.comp wP.continuous).continuousAt.eventually
      (eventually_gt_nhds hp)
  have hinv := iJ.mono (fun z hz => pye C q hz)
  have d7 := iJ.mono (fun z hz => lRr C q hz)
  let v : cZ := mfderiv (𝓡 3) (𝓡 3) f p a
  have hv : v ≠ 0 := by
    intro hz
    apply ha
    exact hinv.self_of_nhds.injective (hz.trans (map_zero _).symm)
  refine ⟨v, hv, ?_⟩
  have asQ := D0.ewE D
    (lRs C q hp) hinv d7 a a
  have hzero := fmi 0 (by norm_num) D0 q s 2 2
  have hz : D0.e4 p a a = 0 := by
    change D0.e4 p a a = inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) 0 at hzero
    simpa only [inner_zero_left] using hzero
  change D0.e4 p a a = D.e4 (f p) v v at asQ
  rw [heq, hz] at asQ
  exact asQ.symm
theorem w4b (D : aO g) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r → ∃ v : cZ,
      v ≠ 0 ∧ D.e4 (r • EuclideanSpace.single (2 : Fin 3) 1) v v = 0 := by
  have hc : Continuous (fun q : aZ => C.coordinate (q, 0)) :=
    C.av5.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun q => ⟨mem_univ q, neg_lt_zero.mpr C.bm3⟩)
  let K := C.vQ ∪ range (fun q : aZ => C.coordinate (q, 0))
  have hK : Qc K := C.b6I.union (isCompact_range hc)
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max 0 B + 1
  have hR : 0 < R := by dsimp only [R]; linarith [le_max_left (0 : ℝ) B]
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hr0 : 0 < r := hR.trans_le hr
  have hrB : B < r := by dsimp only [R] at hr; linarith [le_max_right (0 : ℝ) B]
  let p : cZ := r • EuclideanSpace.single (2 : Fin 3) 1
  have hnorm : ‖p‖ = r := by simp [p, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  have hpK : p ∉ K := by
    intro hp
    have hh := hB (mem_image_of_mem _ hp)
    rw [hnorm] at hh
    exact (not_le_of_gt hrB) hh
  have hpc : p ∈ C.carrier := by
    rw [C.aCZ]
    refine ⟨mem_univ _, ?_⟩
    intro hball
    apply hpK
    apply Or.inl
    rw [C.dD9]
    change g.edist 0 p < ENNReal.ofReal C.radius at hball
    exact le_of_lt hball
  have hs0 := C.inverse_domain p hpc
  have hs : 0 < (C.inverse p).2 := by
    apply lt_of_le_of_ne hs0
    intro hz
    apply hpK
    apply Or.inr
    refine ⟨(C.inverse p).1, ?_⟩
    rw [hz]
    exact C.aZ2 hpc
  obtain ⟨v, hv, aag⟩ := w4a C D (C.inverse p).1 hs
  refine ⟨v, hv, ?_⟩
  change D.e4 (C.coordinate (C.inverse p)) v v = 0 at aag
  rw [C.aZ2 hpc] at aag
  exact aag
end PoincareMT.lN.Uniqueness
end
section
open Set
open scoped Manifold ContDiff
noncomputable section
namespace PoincareMT
theorem sQo {n : ℕ} {M : Type*} [Qb M]
    [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f) (eta : ℝ) (jh : 0 < eta) :
    ∃ h : aZ → M, ContMDiff (𝓡 2) (𝓡 n) 1 h ∧
      aOV g h < aGY g f + eta ∧
      (aFp h → aFp f) :=
  sQp q6.sOf g f hf eta jh
theorem sMr {n : ℕ} {M : Type*} [Qb M]
    [ChartedSpace (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) :
    sInf (aGY g '' {f | ContMDiff (𝓡 2) (𝓡 n) 1 f ∧
      ¬ aFp f}) =
    sInf (aOV g '' {f | ContMDiff (𝓡 2) (𝓡 n) 1 f ∧
      ¬ aFp f}) := by
  let S : Set (aZ → M) :=
    {f | ContMDiff (𝓡 2) (𝓡 n) 1 f ∧ ¬ aFp f}
  change sInf (aGY g '' S) = sInf (aOV g '' S)
  have hA : BddBelow (aGY g '' S) := ⟨0, by
    rintro _ ⟨f, -, rfl⟩; exact g8J g f⟩
  have hE : BddBelow (aOV g '' S) := ⟨0, by
    rintro _ ⟨f, -, rfl⟩; exact jhd g f⟩
  by_cases hS : S.Nonempty
  · apply le_antisymm
    · refine le_csInf (hS.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact (csInf_le hA ⟨f, hf, rfl⟩).trans
        (kKZ g f (eIi g f hf.1))
    · refine le_csInf (hS.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      by_contra hn
      obtain ⟨h, hh, he, sQq⟩ := sQo g f hf.1
        (sInf (aOV g '' S) - aGY g f) (sub_pos.mpr (lt_of_not_ge hn))
      have hb := csInf_le hE ⟨h, ⟨hh, fun aag => hf.2 (sQq aag)⟩, rfl⟩
      linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    simp
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zQh
    (D : PartialDiffeomorph 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
    (A : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hDn : ∀ z ∈ D.source, ‖A.symm (D z)‖ = 1 + z.2) :
    ∃ m : Qa E2 S2,
      m.source = {y | (y, (0 : Real)) ∈ D.source} ∧
      ∀ y ∈ m.source, A (m y) = D (y, 0) := by
  let B : E2 → E3 := fun y => A.symm (D (y, 0))
  let k : E2 → S2 := bYp ∘ B
  let l : S2 → E2 := fun q => (D.symm (A q)).1
  let V : Set E2 := {y | (y, (0 : Real)) ∈ D.source}
  let W : Set S2 := {q | A q ∈ D.target}
  have hV : IsOpen V := D.open_source.preimage (continuous_id.prodMk continuous_const)
  have hW : IsOpen W := D.open_target.preimage (A.continuous.comp continuous_subtype_val)
  have bHU (y : E2) (hy : y ∈ V) : ‖B y‖ = 1 := by
    simpa only [add_zero] using hDn (y, 0) hy
  have qyd (y : E2) (hy : y ∈ V) : (k y : E3) = B y := by
    rw [show k y = bYp (B y) from rfl,
      gOU (norm_ne_zero_iff.mp (by rw [bHU y hy]; norm_num)),
      bHU y hy, inv_one, one_smul]
  have hAk (y : E2) (hy : y ∈ V) : A (k y) = D (y, 0) := by
    rw [qyd y hy]
    exact A.apply_symm_apply _
  have zQi (q : S2) (hq : q ∈ W) : (D.symm (A q)).2 = 0 := by
    have hinv : D (D.symm (A q)) = A q := D.right_inv hq
    have hh := hDn (D.symm (A q)) (D.map_target hq)
    rw [hinv, A.symm_apply_apply, norm_eq_of_mem_sphere q] at hh
    linarith
  have j8e (q : S2) (hq : q ∈ W) : (l q, 0) = D.symm (A q) :=
    Prod.ext rfl (zQi q hq).symm
  have a29 : MapsTo k V W := fun y hy => by
    change A (k y) ∈ D.target
    rw [hAk y hy]
    exact D.map_source hy
  have fff : MapsTo l W V := fun q hq => by
    change (l q, 0) ∈ D.source
    rw [j8e q hq]
    exact D.map_target hq
  have hleft (y : E2) (hy : y ∈ V) : l (k y) = y := by
    change (D.symm (A (k y))).1 = y
    rw [hAk y hy]
    have hi : D.symm (D (y, 0)) = (y, 0) := D.left_inv hy
    rw [hi]
  have hright (q : S2) (hq : q ∈ W) : k (l q) = q := by
    apply Subtype.ext
    rw [qyd _ (fff hq)]
    change A.symm (D (l q, 0)) = q
    rw [j8e q hq]
    have hi : D (D.symm (A q)) = A q := D.right_inv hq
    rw [hi, A.symm_apply_apply]
  have hk : Qf k V := by
    intro y hy
    have hd := D.contMDiffOn_toFun.contDiffOn.contDiffAt (D.open_source.mem_nhds hy)
    have hB := A.symm.contMDiff.contMDiffAt.contDiffAt.comp y
      (hd.comp y (contDiffAt_id.prodMk contDiffAt_const))
    change ContDiffAt Real ∞ B y at hB
    exact ((iJe
      (norm_ne_zero_iff.mp (by rw [bHU y hy]; norm_num))).continuousAt.comp
        hB.continuousAt).continuousWithinAt
  have hl : Qf l W := continuous_fst.comp_continuousOn
    (D.symm.toOpenPartialHomeomorph.continuousOn.comp
      (A.continuous.comp continuous_subtype_val).continuousOn (fun q hq => hq))
  let m : Qa E2 S2 :=
    { toPartialEquiv :=
        { toFun := k
          invFun := l
          source := V
          target := W
          map_source' := a29
          map_target' := fff
          left_inv' := hleft
          right_inv' := hright }
      open_source := hV
      open_target := hW
      continuousOn_toFun := hk
      continuousOn_invFun := hl }
  exact ⟨m, rfl, hAk⟩
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zQj
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (H G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3)
    (D : PartialDiffeomorph 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
    (hDn : ∀ z ∈ D.source,
      ‖data.toalJ.aa7.symm (D z)‖ = 1 + z.2)
    (hDq : ∀ q ∈ sphere (0 : E2) 1,
      D (q, 0) = data.toalJ.aa7 (data.am9 i q))
    (T : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hTs : T.source ⊆ (data.aUY i).source)
    {O : Set E2} (hO : IsOpen O) (hcO : sphere (0 : E2) 1 ⊆ O)
    (hOT : O ⊆ T.target) (hOD : ∀ y ∈ O, (y, 0) ∈ D.source)
    (hmatch : ∀ y ∈ O,
      G (eAA data H i (T.symm y)) = D (y, 0)) :
    ∃ U : Set E3, IsOpen U ∧
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (G '' (data.toalJ.flatten.symm ''
        (H '' (data.toalJ.flatten '' range g)))) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
  obtain ⟨m, hms, hm⟩ := zQh D
    data.toalJ.aa7 hDn
  let s : S2 → E3 := G ∘ data.toalJ.flatten.symm ∘
    H ∘ data.toalJ.flatten ∘ g
  let t : S2 → E3 := fun q => data.toalJ.aa7 q
  let n := T.toOpenPartialHomeomorph.symm.trans (data.aUY i)
  have hs : Topology.IsEmbedding s := G.toHomeomorph.isEmbedding.comp
    (data.toalJ.flatten.symm.toHomeomorph.isEmbedding.comp
      (H.toHomeomorph.isEmbedding.comp
        (data.toalJ.flatten.toHomeomorph.isEmbedding.comp
          (M.tree.bhS hg).isEmbedding)))
  have ht : Topology.IsEmbedding t :=
    data.toalJ.aa7.toHomeomorph.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  have hOn : O ⊆ n.source := fun y hy => ⟨hOT hy, hTs (T.map_target (hOT hy))⟩
  have hOm : O ⊆ m.source := by rw [hms]; exact hOD
  have heq : EqOn (s ∘ n) (t ∘ m) O := by
    intro y hy
    change G (data.toalJ.flatten.symm
      (H (data.toalJ.flatten (g (data.aUY i (T.symm y)))))) = _
    rw [← j8f, hmatch y hy]
    exact (hm y (hOm hy)).symm
  obtain ⟨U, hU, hOU, awY⟩ := zNK
    hs ht n m hO hOn hOm heq
  refine ⟨U, hU, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hh := hOU (mem_image_of_mem (s ∘ n) (hcO hy))
    rw [heq (hcO hy)] at hh
    change data.toalJ.aa7 (m y) ∈ U at hh
    rw [hm y (hOm (hcO hy)), hDq y hy] at hh
    exact hh
  · have hsr : range s = G '' (data.toalJ.flatten.symm ''
        (H '' (data.toalJ.flatten '' range g))) := by
      simp only [s, range_comp]
    have htr : range t = data.toalJ.aa7 '' sphere (0 : E3) 1 := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact mem_image_of_mem _ q.property
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    rwa [hsr, htr] at awY
theorem zQk
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) {N : Set E3} (hN : IsOpen N)
    (eY9 : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ N) :
    ∃ (S U : Set E3), Qc S ∧ S ⊆ N ∧ IsOpen U ∧
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        (G '' (data.toalJ.flatten.symm ''
          (H '' (data.toalJ.flatten '' range g)))) ∩ U =
          (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
  obtain ⟨c, D, T, O, S, _, _, hDq, hDh, _, _, hTs, hO, hcO, _, hOT, hOD,
      hS, hSN, _, G, hfix, ju, sW, hmap⟩ :=
    zQl
      data hg Φ χ H hH hχ apm ae0 i hN eY9
  obtain ⟨U, hU, hcU, heq⟩ := zQj
    data hg H G i D (fun z hz => (hDh z hz).2) hDq T hTs hO hcO
      (subset_closure.trans hOT) (fun y hy => hOD y (subset_closure hy))
      (fun y hy => hmap y (subset_closure hy))
  exact ⟨S, U, hS, hSN, hU, hcU, G, hfix, ju, sW, heq⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
def f3d (d : alJ M P p e) {η : Real}
    (a : c3S d η) (i : Fin 3) (q : S1) : E3 :=
  d.flatten (d.aa7 (a.f3i i q))
theorem zBf
    (d : alJ M P p e) {η : Real}
    (a : c3S d η) (i : Fin 3) :
    Continuous (f3d d a i) := by
  have hc : Continuous (a.f3i i) := by
    fin_cases i
    · exact (a.a9X 0).continuous
    · exact (a.a9X 1).continuous
    · exact a.eNi.continuous
  exact d.flatten.continuous.comp
    (d.aa7.continuous.comp (continuous_subtype_val.comp hc))
theorem qrf (d : alJ M P p e) (z : Real) :
    (fun q : S2 => d.flatten (d.aa7 q)) ''
      {q | inner Real (M.v : E3) (d.aa7 q) = z} = Saddle.slice (d.B z) z := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  have ju (y : E3) : d.flatten y 2 = inner Real (M.v : E3) y := by
    change d.frame (d.D y) 2 = _
    rw [d.bjF, d.brz]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hh : d.flatten (d.aa7 q) 2 = z := (ju _).trans hq
    change Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q))) z ∈
      d.flatten '' (d.aa7 '' sphere (0 : E3) 1) ∧ _
    refine ⟨?_, hh⟩
    rw [← hh, jU]
    exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
  · rintro ⟨hq, hh⟩
    obtain ⟨w, ⟨q, hq, rfl⟩, heq⟩ := hq
    have heq' : d.flatten (d.aa7 q) = y := by
      rw [← hh, jU] at heq
      exact heq
    refine ⟨⟨q, hq⟩, ?_, heq'⟩
    change inner Real (M.v : E3) (d.aa7 q) = z
    rw [← ju, heq', hh]
theorem zBh
    (d : alJ M P p e) (a : c3S d d.eta) :
    (⋃ i, range (f3d d a i)) =
      Saddle.slice (d.B d.ends.adT) d.ends.adT ∪
      Saddle.slice (d.B d.ends.adM) d.ends.adM := by
  have hr (i) : range (f3d d a i) =
      (fun q : S2 => d.flatten (d.aa7 q)) '' range (a.f3i i) := by
    change range ((fun q : S2 => d.flatten (d.aa7 q)) ∘ a.f3i i) = _
    rw [range_comp]
  have hi : (⋃ i, range (a.f3i i)) =
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) = d.ends.adT} ∪
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) = d.ends.adM} := by
    rw [d.bYi, d.bYj, a.iHK, a.iHL]
    ext q
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h₀ | h₁) | h₂)
      · exact ⟨0, h₀⟩
      · exact ⟨1, h₁⟩
      · exact ⟨2, h₂⟩
  simp_rw [hr]
  rw [← image_iUnion, hi, image_union,
    qrf, qrf]
theorem mq9
    (d : alJ M P p e) {η : Real} (a : c3S d η)
    (b : j6g d η a) (i : Fin 3) :
    range (f3d d a i) =
      (fun x => d.flatten (d.aa7 (b.chart i x))) '' sphere (0 : E2) 1 := by
  change range ((fun q : S2 => d.flatten (d.aa7 q)) ∘ a.f3i i) = _
  rw [range_comp, ← b.boundary i, image_image]
theorem zBg
    (d : alJ M P p e) {η : Real} (a : c3S d η)
    (b : j6g d η a) :
    Pairwise (fun i j => Disjoint (range (f3d d a i))
      (range (f3d d a j))) := by
  have hinj : Injective (fun q : S2 => d.flatten (d.aa7 q)) :=
    d.flatten.injective.comp (d.aa7.injective.comp Subtype.val_injective)
  intro i j hij
  have hd := (b.disjoint i j hij).mono (image_mono sphere_subset_closedBall)
    (image_mono sphere_subset_closedBall)
  rw [mq9 d a b i, mq9 d a b j]
  simpa only [image_image] using (Set.disjoint_image_iff hinj).mpr hd
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
set_option maxHeartbeats 800000 in
theorem j3.aby3
    {aJl X ι : Type*}
    [Qe aJl] [NormedSpace ℝ aJl] [FiniteDimensional ℝ aJl]
    [DecidableEq aJl] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qc K) (hR : IsClosed R) (hKR : K ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (hC : IsClosed C) (bgj : IsConnected C) (hCR : C ⊆ R)
    (hBC : frontier R ⊆ C) (hF : Qc F) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hjK : MapsTo j D K) (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (duX : aEh.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    {cjj : ℕ}
    (beH : Fin cjj ↪ aEh.lJ.pZ.ConnectedComponent)
    (gold : aJl → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (Old : Fin cjj → Set X)
    (dZR : ∀ i, Old i = gold '' (aEh.abX (beH i)).space)
    (e34 : ∀ i, Qc (Old i)) (fw6 : ∀ i, IsConnected (Old i))
    (dhE : (⋃ i, Old i) = F)
    (fw7 : ∀ i, ∀ y ∈ Old i, _root_.connectedComponentIn F y = Old i)
    (fw8 : Pairwise fun i k => Disjoint (Old i) (Old k))
    (beG : Fin cjj → ℕ)
    (fw9 : ∀ i, Nat.card (aEh.abX (beH i)).vertices +
      Nat.card (Triangle
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * beG i = Nat.card (Edge
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2) :
    ∃ M bHd : Set X,
      Qc M ∧ IsConnected M ∧ j3 e M ∧ C ⊆ M ∧ M ⊆ R ∧
      bHd.Nonempty ∧ Qc bHd ∧ bHd ⊆ interior R ∧
      Disjoint (frontier R) bHd ∧ frontier M = frontier R ∪ bHd ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' bHd ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      (∀ (y : R) (p : Path y y),
        (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' bHd) →
        ∃ H : p.Homotopy (Path.refl y), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
      ∃ (Z : Set X) (s : Finset Z) (A : SimplicialComplex ℝ (s → ℝ × V3))
        (g : (s → ℝ × V3) → X)
        (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
        (S : Fin n → Set X) (aAI : Fin n → ℕ),
        A.faces.Finite ∧ (∀ t ∈ A.faces, t.card ≤ 3) ∧
        e5 e g A.space ∧ InjOn g A.space ∧
        (∀ i, S i = g '' (A.abX (pick i)).space) ∧
        (∀ i, Qc (S i)) ∧ (∀ i, IsConnected (S i)) ∧
        (⋃ i, S i) = bHd ∧
        (∀ i, ∀ y ∈ S i, _root_.connectedComponentIn bHd y = S i) ∧
        (Pairwise fun i k => Disjoint (S i) (S k)) ∧
        (∀ i, Nat.card (A.abX (pick i)).vertices +
          Nat.card (Triangle
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
          2 * aAI i = Nat.card (Edge
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
        (∀ i, aAI i = 0 → Nonempty (oG e (S i))) ∧
        Wall.bwV ((List.finRange n).map aAI) <
          Wall.bwV ((List.finRange cjj).map beG) := by
  obtain ⟨P, anW, x, M, cQ, hPL, hcompact, hsub, heq, bRb,
    bjJ, hx, hM, hMc, bNd, cEZ, hCM, coV, hMR,
    hne, gbA, gbB, hdisj, a3u, e3P, dZN, iXA,
    iWg, aMH⟩ :=
    he.aby4 hK hR hKR beF j6
      hC bgj hCR hBC hF hFR aHb hrel cW hloops
      hj hemb hjK hjC kZ
  obtain ⟨_, _, j8⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have hFK : F ⊆ K := fun _ hz => he.closed.frontier_subset (cW.symm ▸ Or.inr hz)
  have a0V : P.wR ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have aor : F ∪ P.wR ⊆ K := union_subset hFK a0V
  have hne' : (anW ∩ _root_.connectedComponentIn P.vY x).Nonempty := hM ▸ hne
  obtain ⟨_, _, s, phi, B, A, g, n, fxa, S, aAI, kept, select, pick,
    _, _, _, _, _, _, _, _, _, _, hB, hAB, hA, hg, hgi, hpure, _, _, _, _,
    himage, hunion, hdisjoint, aqt, hcount, aaW, _, _, _, aRe⟩ :=
    P.rfI j8 subset_rfl cQ
      (fun ε hpos hle => (aMH ε hpos hle).2) hloops hBC
      hPL hcompact bRb bjJ heq x hne'
      he hK aor rim lW anv aEh duX duY
      beH gold bMI duZ Old dZR e34 fw6
      dhE fw7 fw8 beG fw9
  have hAS : A.space ⊆ B.space := SimplicialComplex.zV hAB
  have hdim : ∀ t ∈ A.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq hu
  refine ⟨M, anW ∩ M, hMc, bNd, cEZ, hCM, hMR, hne, gbA, gbB,
    hdisj, a3u, e3P, dZN, iWg, P.vY, s, A,
    (fun z => (g z : X)), kept.length, pick, S ∘ select, aAI ∘ select,
    hA, hdim, hg.restrict_finite A hA hAS, hgi.mono hAS, himage,
    (fun i => (aqt i).1), (fun i => (aqt i).2.1), ?_, ?_,
    hdisjoint, hcount, aaW, aRe⟩
  · exact hM.symm ▸ hunion
  · intro i y hy
    exact hM.symm ▸ (aqt i).2.2.2.1 y hy
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem j3.abzs
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qc K) (hR : IsClosed R) (hKR : K ⊆ R)
    (hC : IsClosed C) (hBC : frontier R ⊆ C) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (e4a : MapsTo j D (interior K)ᶜ) (hjR : MapsTo j D R)
    (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q) :
    ∃ H L : Set X,
      Qc H ∧ j3 e H ∧ K ∪ j '' D ⊆ interior H ∧
      L = H ∩ (interior K)ᶜ ∧ Qc L ∧ j3 e L ∧
      ∃ (P : uY e L j) (anW : Set X),
        MapsTo P.map (D ×ˢ I) (interior H ∩ (R \ C)) ∧
        IsOpen ((Subtype.val : L → X) ⁻¹' P.acw) ∧
        j3 e P.vY ∧ Qc P.vY ∧
        j3 e (K ∪ P.wR) ∧ Qc (K ∪ P.wR) ∧
        K ∪ P.wR ⊆ R ∧
        P.wR ∩ K = P.map '' (Q ×ˢ J) ∧
        anW = (F \ P.acw) ∪ P.agy ∧ Qc anW ∧
        anW ⊆ R \ C ∧ Disjoint (frontier R) anW ∧
        frontier (K ∪ P.wR) = frontier R ∪ anW ∧
        frontier ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR)) =
          (Subtype.val : R → X) ⁻¹' anW ∧
        ((Subtype.val : R → X) ⁻¹' C ⊆
          interior ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR))) ∧
        ((Subtype.val : R → X) ⁻¹' frontier R ⊆
          interior ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR))) ∧
        Disjoint P.wR C ∧ (K ∪ P.wR) ∩ C = K ∩ C ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          IsOpen ((Subtype.val : L → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
          IsOpen ((Subtype.val : frontier L → X) ⁻¹'
            (P.map '' (Q ×ˢ Ioo (-ε) ε))) ∧
          IsOpen ((Subtype.val : frontier K → X) ⁻¹'
            (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨hU, hFU, _⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have hjU : j '' D ⊆ R \ C := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨hjR hz, fun h => disjoint_left.mp hjC ⟨z, hz, rfl⟩ h⟩
  have brJ : ∀ z : D, j z ∈ frontier K ↔ (z : V2) ∈ Q := by
    intro z
    rw [cW]
    constructor
    · rintro (hzB | hzF)
      · exact False.elim ((hjU ⟨z, z.property, rfl⟩).2 (hBC hzB))
      · exact (kZ z).mp hzF
    · exact fun hz => Or.inr ((kZ z).mpr hz)
  obtain ⟨H, L, hH, hPH, lP, hLE, hL, hPL, brD,
    P, cQ, hopen, b25, m2f, hint, bUH, adq, hcover, hne, aMH⟩ :=
    he.abzg hK hj hemb e4a brJ hU hjU
  have aa9 : P.wR ⊆ interior H ∩ (R \ C) := by
    rintro x ⟨z, hz, rfl⟩
    exact cQ ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨bwL, dZT, _, _, abzI, abzJ⟩ :=
    P.mDn he hK (fun _ hx => lP (Or.inl hx)) hLE brD
      (fun _ hx => (aa9 hx).1) b25 hint bUH adq aMH
  have df0 : K ∪ P.wR ⊆ R := union_subset hKR (fun _ hx => (aa9 hx).2.1)
  have eBx : Disjoint P.wR C :=
    disjoint_left.mpr (fun _ hx => (aa9 hx).2.2)
  have fsH : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have m2k : P.agy ⊆ P.wR := fun _ hx => (adq.symm ▸ hx).1
  have bSu : P.wR ∩ K = P.map '' (Q ×ˢ J) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxK⟩
      have aP5 : z ∈ D ×ˢ I := ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have iXF : P.map z ∉ interior K := (hLE.subset (P.inside aP5)).2
      have ag8 : P.map z ∈ frontier L :=
        brD.symm.subset (Or.inl ⟨subset_closure hxK, iXF⟩)
      exact ⟨z, ⟨(P.proper z aP5).mp ag8, hz.2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have aP5 : z ∈ D ×ˢ I :=
        ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      refine ⟨⟨z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, rfl⟩, ?_⟩
      rcases brD.subset ((P.proper z aP5).mpr hz.1) with hxK | hxH
      · exact he.closed.frontier_subset hxK
      · exact False.elim (hxH.1.2 (cQ aP5).1)
  let anW := (F \ P.acw) ∪ P.agy
  have cWC : anW ⊆ R \ C := by
    rintro x (hx | hx)
    · exact hFU hx.1
    · exact (aa9 (m2k hx)).2
  have iXG : Disjoint (frontier R) anW :=
    disjoint_left.mpr (fun _ hxB hx => (cWC hx).2 (hBC hxB))
  have bjJ : frontier (K ∪ P.wR) = frontier R ∪ anW := by
    rw [abzI, cW]
    ext x
    constructor
    · rintro (⟨hxB | hxF, hxnot⟩ | arW)
      · exact Or.inl hxB
      · exact Or.inr (Or.inl ⟨hxF, hxnot⟩)
      · exact Or.inr (Or.inr arW)
    · rintro (hxB | (hxF | arW))
      · exact Or.inl ⟨Or.inl hxB, fun h =>
          disjoint_left.mp eBx (fsH h) (hBC hxB)⟩
      · exact Or.inl ⟨Or.inr hxF.1, hxF.2⟩
      · exact Or.inr arW
  have e36 : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR)) :=
    aHb.trans (interior_mono (preimage_mono subset_union_left))
  have iXH : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR)) :=
    fun _ hx => e36 (hBC hx)
  have eip : anW ⊆ interior R := by
    intro x hx
    exact (mem_interior_iff_notMem_frontier (cWC hx).1).mpr
      (fun h => (cWC hx).2 (hBC h))
  have e35 := Set.kmu hR dZT.isClosed
    df0 eip iXH bjJ
  have d8R : Qc ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' dZT
      (fun x hx => ⟨⟨x, df0 hx⟩, rfl⟩)
  have gKL := d8R.of_isClosed_subset isClosed_frontier
    (dZT.isClosed.preimage continuous_subtype_val).frontier_subset
  have dWa : Qc anW := by
    have hh := gKL.image continuous_subtype_val
    have himage : (Subtype.val : R → X) ''
        frontier ((Subtype.val : R → X) ⁻¹' (K ∪ P.wR)) = anW := by
      rw [e35]
      apply Subset.antisymm
      · rintro x ⟨y, hy, rfl⟩
        exact hy
      · intro x hx
        exact ⟨⟨x, (cWC hx).1⟩, hx, rfl⟩
    exact himage ▸ hh
  have nT : (K ∪ P.wR) ∩ C = K ∩ C := by
    ext x
    constructor
    · rintro ⟨hxK | biw, hxC⟩
      · exact ⟨hxK, hxC⟩
      · exact False.elim (disjoint_left.mp eBx biw hxC)
    · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
  exact ⟨H, L, hH, hPH, lP, hLE, hL, hPL, P, anW,
    cQ, hopen, b25, m2f, bwL, dZT, df0, bSu,
    rfl, dWa, cWC, iXG, bjJ, e35, e36, iXH,
    eBx, nT, abzJ⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUI
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        ax3.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (aQT : ∀ j sign, ↥(afy j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign),
      axis.f8 ∧ (∀ j sign, (aQT j sign).f8) ∧
      (∀ j sign (t : Icc (0 : ℝ) 1),
        (aQT j sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      ∀ signs : Fin 2 → Bool,
        let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
        let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
          (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
        ∃ map : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ≃ₜ ↥(V.space ∩ cuts),
          map.f8 ∧
          (∀ j (z : ↥(afy j (signs j.rev) ×ˢ Icc (0 : ℝ) 1)),
            (map ⟨z, c5u signs j z.property.1, z.property.2⟩ : D.sample → ℝ × V3) =
              aQT j (signs j.rev) z) ∧
          (∀ b (z : ahI (signs 0) (signs 1)),
            (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
              G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩) ∧
          (∀ t : Icc (0 : ℝ) 1,
            (map ⟨((0, 0), t), c5u signs 0 (left_mem_segment ℝ _ _),
              t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
          ∀ z : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1),
            (z : P2 × ℝ) ∈ (bU5 (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ∪
              cMx (signs 0) (signs 1) 0 1 ↔
                (map z : D.sample → ℝ × V3) ∈ boundary := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.m6 (s b)).space
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ ax3.side sign (c j.rev z)}
  obtain ⟨axis, aIK, _, _, dBV⟩ := D.mUJ lP v hv C hC n8
    mJ s hs hcard hvs hdisj G hG hQ hcenter
  choose aQT dhc eDo aFL cV8 dJd f9p using dBV
  have hJV (b : Bool) : J b ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs b)))
  refine ⟨axis, aQT, aIK, dhc, eDo, ?_⟩
  intro signs
  let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (c j z)}
  let faces := fun j => face j (signs j.rev)
  let quarters := fun b => J b ∩ cuts
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, c j z = 0)}
  have bpD (b : Bool) : ∃ bU6 : ahI (signs 0) (signs 1) ≃ₜ quarters b,
      bU6.f8 ∧ ∀ z : ahI (signs 0) (signs 1),
        (bU6 z : D.sample → ℝ × V3) =
          G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩ := by
    apply iTg (G b) (hG b)
      (signs 0) (signs 1) inter_subset_left
    intro z
    simpa [a8p, bU7, aCH, quarters,
      cuts, c, ax3.side, Fin.forall_fin_two] using hQ b (signs 0) (signs 1) z
  choose bU6 aMB abR using bpD
  obtain ⟨rim, aSZ, hSub, hOut, dqb, _, aDG, _, eh0⟩ :=
    D.mUK lP v hv C hC n8 mJ aer s hs hcard hvs hdisj signs
  have hA (z : ↥(afy 0 (signs 1) ×ˢ Icc (0 : ℝ) 1)) :
      (z : P2 × ℝ).1 = (0, 0) ↔ (aQT 0 (signs 1) z : D.sample → ℝ × V3) ∈ Z := by
    simpa only [cpF, mem_prod, mem_singleton_iff, z.property.2, and_true]
      using cV8 0 (signs 1) z
  have cJ4 (b : Bool) (j : Fin 2) (z : ahI (signs 0) (signs 1)) :
      (bU6 b z : D.sample → ℝ × V3) ∈ faces j ↔ (z : P2) ∈ afy j (signs j.rev) := by
    rw [abR]
    let zd : oN := ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩
    have hzJ := (G b zd).property
    have hzV := hJV b hzJ
    have hi : (G b zd : D.sample → ℝ × V3) ∈ faces j ↔
        (G b zd : D.sample → ℝ × V3) ∈ cw3 (J b) c (fun _ => true) j (signs j.rev) :=
      ⟨fun h => ⟨hzJ, h.2⟩, fun h => ⟨hzV, h.2⟩⟩
    exact hi.trans (gUU (J b) c (G b) (hQ b) j (signs j.rev) zd).symm
  have br1 (j : Fin 2) (b : Bool) (z : afy j (signs j.rev)) :
      (aQT j (signs j.rev) ⟨(z, if b then 1 else 0), z.property,
        by cases b <;> simp⟩ : D.sample → ℝ × V3) =
          bU6 b ⟨z, c5u signs j z.property⟩ := by
    rw [abR]
    exact aFL j (signs j.rev) b z
  obtain ⟨map, hmap, bzd, f9q, ecY⟩ := kjy
    signs 0 1 zero_lt_one faces quarters Z _ _ rim dqb aSZ hSub hOut
      (fun j => aQT j (signs j.rev)) bU6
      (fun j => dhc j (signs j.rev)) aMB aDG eh0
      (fun t => (axis t : D.sample → ℝ × V3)) hA
      (fun j => eDo j (signs j.rev)) cJ4 br1
  refine ⟨map, hmap, bzd, ?_, ?_, ecY⟩
  · intro b z
    exact (f9q b z).trans (abR b z)
  · intro t
    exact (bzd 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans
      (eDo 0 (signs 1) t)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUu
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ V.space),
      axis.f8 ∧ map.f8 ∧
      (∀ b (z : oN),
        (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z) ∧
      (∀ t : Icc (0 : ℝ) 1,
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      (∀ eps delta (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map z : D.sample → ℝ × V3) ∈ V.space ∩ {w | ∀ j : Fin 2,
            if (![eps, delta] j) then 0 ≤ C.chart (D.inverse w) j.castSucc
              else C.chart (D.inverse w) j.castSucc ≤ 0}) ∧
      (∀ j (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ alP j ↔ C.chart (D.inverse (map z)) j.castSucc = 0) ∧
      (∀ z : ↥(oN ×ˢ Icc (0 : ℝ) 1),
        (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space) ∧
      ∀ b (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (map z : D.sample → ℝ × V3) ∈ (D.complex.m6 (s b)).space ↔
          (z : P2 × ℝ).2 = if b then 1 else 0 := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let coords := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let ab0 := fun eps delta : Bool => V.space ∩ {z | ∀ j : Fin 2,
    if (![eps, delta] j) then 0 ≤ coords j z else coords j z ≤ 0}
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ coords j z = 0 ∧ ax3.side sign (coords j.rev z)}
  obtain ⟨axis, aQT, aIK, _, _, e23⟩ := D.mUI lP v hv C
    hC n8 mJ aer s hs hcard hvs hdisj G hG hQ hcenter
  have bKj (eps delta : Bool) : ab0 eps delta =
      a8p V.space coords (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro j
      fin_cases j
      · exact h0
      · exact h1
  have bzd (j : Fin 2) (sign : Bool) : face j sign =
      cw3 V.space coords (fun _ => true) j sign := rfl
  have cEP : {z | z ∈ V.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (mJ z (D.cV5 v hv hz.1)).mpr
      ⟨interior_subset (lP (D.inverse z).property), hz.2⟩⟩,
      fun hz => ⟨hz.1, ((mJ z (D.cV5 v hv hz.1)).mp hz.2).2⟩⟩
  have aDG (eps delta : Bool) :
      ab0 eps delta ∩ ab0 eps (!delta) = face 1 eps ∧
      ab0 eps delta ∩ ab0 (!eps) delta = face 0 delta ∧
      ab0 eps delta ∩ ab0 (!eps) (!delta) = Z := by
    have h := dJf V.space coords (fun _ => true) eps delta
    rw [bKj, bKj, bKj, bKj, bzd, bzd, ← cEP]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have cpv (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [bzd, bzd, ← cEP]
    exact (dJf V.space coords (fun _ => true) eps delta).2.2.2
  have dqK : (⋃ eps, ⋃ delta, ab0 eps delta) = V.space := by
    simp only [bKj]
    exact kjz V.space coords (fun _ => true)
  choose maps eh1 eh2 f9t eh3 mUS using
    fun eps delta => e23 ![eps, delta]
  have h0 (eps delta : Bool) (z : ↥(afy 0 delta ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (bgr eps delta).1
        (Or.inr (Or.inl z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          aQT 0 delta z := eh2 eps delta 0 z
  have h1 (eps delta : Bool) (z : ↥(afy 1 eps ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (bgr eps delta).1
        (Or.inr (Or.inr z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          aQT 1 eps z := eh2 eps delta 1 z
  obtain ⟨map, hmap, aas, hmem⟩ := kjA 0 1 ab0 face Z V.space
    aQT maps eh1 aDG cpv dqK h0 h1
      (fun t => (axis t : D.sample → ℝ × V3)) eh3
  have aFL (b : Bool) (z : oN) :
      (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z := by
    obtain ⟨eps, oQ⟩ := mem_iUnion.mp z.property
    obtain ⟨delta, hz⟩ := mem_iUnion.mp oQ
    exact (aas eps delta ⟨(z, if b then 1 else 0), hz, by cases b <;> simp⟩).trans
      (f9t eps delta b ⟨z, hz⟩)
  refine ⟨axis, map, aIK, hmap, aFL, ?_, hmem, ?_, ?_, ?_⟩
  · intro t
    exact (aas false false ⟨((0, 0), t), dJa, t.property⟩).trans
      (eh3 false false t)
  · exact kjB map coords hmem
  · intro z
    exact (iTj map coords hmem cEP z).trans
      (and_iff_right (map z).property)
  · intro b z
    exact f9u (by cases b <;> simp) map (G b) (aFL b) z
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aal9
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R H K : Set X} {j : V2 → X}
    (P : uY e R j) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (hH : IsCompact H) (he : j3 e H) (hKH : K ⊆ H)
    (hdis : Disjoint (B false) (B true))
    (hR : R = H ∩ (interior K)ᶜ) (hK : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior H))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (N.space ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1)
    (bQc : K = c '' (N.space ×ˢ Icc (-ε) ε))
    (aUp : ∀ a, B a = c '' (N.space ×ˢ {if a then ε else -ε})) :
    ∃ (owner : Bool) (F : V3 × ℝ → X) (g : P2 → V3)
      (k q : Bool → Set V3) (C : Bool → Set (V3 × ℝ)),
      e5 e F (Sphere ×ˢ I) ∧ InjOn F (Sphere ×ˢ I) ∧
      F '' (Sphere ×ˢ I) = K ∧
      (∀ x ∈ Sphere, F (x,1) = (sB owner).map x) ∧
      F '' (Sphere ×ˢ {(0 : ℝ)}) = B (!owner) ∧
      (∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner) ∧
      fF g Annulus ∧ MapsTo g Annulus Sphere ∧
      (sB owner).map '' (g '' Annulus) = P.map '' (Rim ×ˢ J) ∧
      (∀ a, c8 P2 (k a) (q a) ∧ k a ⊆ Sphere ∧
        c8 P2 (Sphere \ (k a \ q a)) (q a) ∧
        (sB owner).map '' q a = P.map '' (Rim ×ˢ {if a then (1/2 : ℝ) else -(1/2)}) ∧
        ((sB owner).map '' k a) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q a) ∧
      Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false) ∧
      (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
        (P.map '' (Rim ×ˢ J)) = B owner ∧
      ∀ a,
        let A := Sphere \ (k a \ q a)
        ∃ (W : ((F '' (A ×ˢ I)) ∪ P.wR : Set X) ≃ₜ
            (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
          (σ : P3 × ℝ → X),
          e5 e σ (frontier (aqr 1) ×ˢ I) ∧
          (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X)) ∧
          (∀ x : ((F '' (A ×ˢ I)) ∪ P.wR : Set X),
            (x : X) ∈ (F '' C a) ∪
              (P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)})) ↔
              (W x : P3 × ℝ).2 = if a then (1 : ℝ) else 0) ∧
          (∀ x : ((F '' (A ×ˢ I)) ∪ P.wR : Set X),
            (x : X) ∈ ((sB owner).map '' k (!a)) ∪
              (P.map '' (Disk ×ˢ {if !a then (1/2 : ℝ) else -(1/2)})) ↔
              (W x : P3 × ℝ).2 = if !a then (1 : ℝ) else 0) ∧
          frontier ((F '' (A ×ˢ I)) ∪ P.wR) =
            ((F '' C a) ∪
              (P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)}))) ∪
            (((sB owner).map '' k (!a)) ∪
              (P.map '' (Disk ×ˢ {if !a then (1/2 : ℝ) else -(1/2)}))) := by
  obtain ⟨owner,g,k,q,C,ayR,hg,hgS,ax9,hk,hkd,hcover,hprod⟩ :=
    P.aaX6 B sB he.compatible hdis hR hK cQ
  obtain ⟨F,hF,hFi,hFK,mNK,_,iQk⟩ := (sB owner).aaX7
    he.compatible N hN c hc hci hε hεle owner (aUp owner)
  have kgN : F '' (Sphere ×ˢ I) = K := hFK.trans bQc.symm
  have aaX8 : F '' (Sphere ×ˢ {(0 : ℝ)}) = B (!owner) := by
    rw [iQk,aUp]
    cases owner <;> rfl
  have htop (A : Set V3) (hAS : A ⊆ Sphere) :
      F '' (A ×ˢ {(1 : ℝ)}) = (sB owner).map '' A := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨z,hz,(mNK z (hAS hz)).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z,1),⟨hz,rfl⟩,mNK z (hAS hz)⟩
  have sW : F '' ((g '' Annulus) ×ˢ {(1 : ℝ)}) = P.map '' (Rim ×ˢ J) :=
    (htop (g '' Annulus) (by rintro _ ⟨z,hz,rfl⟩; exact hgS hz)).trans ax9
  have lW (s : Bool) : F '' (q s ×ˢ {(1 : ℝ)}) =
      P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)}) :=
    (htop (q s) ((hk s).1.1.trans (hk s).2.1)).trans (hk s).2.2.2.1
  refine ⟨owner,F,g,k,q,C,hF,hFi,kgN,mNK,aaX8,ayR,hg,hgS,ax9,
    (fun a => ⟨(hk a).1,(hk a).2.1,(hprod a).1,(hk a).2.2.2.1,(hk a).2.2.2.2⟩),
    hkd,hcover,?_⟩
  intro a
  obtain ⟨hA,aH8,hC,hcap,hball,nZ,kgO,dXN⟩ := hprod a
  let A := Sphere \ (k a \ q a)
  let D : Bool → Set (V3 × ℝ) := fun s => if s = a then C a else k (!a) ×ˢ {(1 : ℝ)}
  have hD (s : Bool) : c8 P2 (D s) (q s ×ˢ {(1 : ℝ)}) := by
    cases a <;> cases s <;> simp only [D,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact hC
    · exact hcap
    · exact hcap
    · exact hC
  have aaX9 (s : Bool) : D s ∩ ((g '' Annulus) ×ˢ {(1 : ℝ)}) = q s ×ˢ {(1 : ℝ)} := by
    cases a <;> cases s <;> simp only [D,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact nZ
    · exact kgO
    · exact kgO
    · exact nZ
  have bbj : Disjoint (D true) (D false) := by
    cases a
    · simpa [D] using dXN
    · simpa [D] using dXN.symm
  have ee5 : c8 P3 (A ×ˢ I)
      (((g '' Annulus) ×ˢ {(1 : ℝ)}) ∪ (D false ∪ D true)) := by
    cases a
    · simpa [D,A] using hball
    · simpa only [D,Bool.false_eq_true,↓reduceIte,Bool.not_true,union_comm (C true)] using hball
  obtain ⟨W,σ,hσ,aBp,hmark,cW⟩ := P.aaYa
    hH he (fun z hz => interior_subset (cQ hz)) hKH F hF hFi kgN
    (show A ⊆ Sphere from sdiff_subset) (subset_union_right.trans aH8.subset)
    sW a0V D q ee5 hD aaX9 bbj lW
  refine ⟨W,σ,hσ,aBp,?_,?_,?_⟩
  · intro x
    simpa only [D,↓reduceIte] using hmark a x
  · intro x
    have hne : (!a) ≠ a := by cases a <;> decide
    simpa only [D,if_neg hne,htop (k (!a)) (hk (!a)).2.1] using hmark (!a) x
  · cases a
    · simpa [D,htop (k true) (hk true).2.1] using cW
    · simpa [D,htop (k false) (hk false).2.1,union_comm] using cW
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace Geometry.aSp
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aaX0 {κ : Type*} [Finite κ]
    (D B : κ → Set V4) (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (bYw : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (D i \ B i))) :
    IsConnected (sphere \ ⋃ i, D i \ B i) := by
  classical
  let Q := sphere \ ⋃ i, D i \ B i
  have hU : IsOpen ((Subtype.val : sphere → V4) ⁻¹' (⋃ i, D i \ B i)) := by
    rw [preimage_iUnion]
    exact isOpen_iUnion bYw
  have himage : (Subtype.val : sphere → V4) ''
      (((Subtype.val : sphere → V4) ⁻¹' (⋃ i, D i \ B i))ᶜ) = Q := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.property, hy⟩,
      fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have hQ : IsClosed Q := by
    rw [← himage]
    exact isClosed_frontier.isClosedMap_subtype_val _ hU.isClosed_compl
  have aph (i : κ) : Q ∩ D i = B i := by
    apply Subset.antisymm
    · intro x hx
      by_contra hnot
      exact hx.1.2 (mem_iUnion.mpr ⟨i, hx.2, hnot⟩)
    · intro x hx
      refine ⟨⟨hDS i ((hD i).1 hx), ?_⟩, (hD i).1 hx⟩
      intro hh
      obtain ⟨k, hk, hkb⟩ := mem_iUnion.mp hh
      by_cases hki : k = i
      · exact hkb (hki.symm ▸ hx)
      · exact disjoint_left.mp (hdis hki) hk ((hD i).1 hx)
  have aAc : Q ∪ ⋃ i, D i = sphere := by
    apply Subset.antisymm
    · exact union_subset sdiff_subset (iUnion_subset hDS)
    · intro x hx
      by_cases hh : x ∈ ⋃ i, D i \ B i
      · obtain ⟨i, hi, _⟩ := mem_iUnion.mp hh
        exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
      · exact Or.inl ⟨hx, hh⟩
  obtain ⟨H, _⟩ := qZJ D B hQ hD hdis aph
  let : SimplyConnectedSpace sphere := qZK
  have czN : ConnectedSpace (Q ∪ ⋃ i, D i : Set V4) := by
    rw [aAc]
    infer_instance
  let : ConnectedSpace (Q ∪ ⋃ i, D i : Set V4) := czN
  have ctp (x y : Q) : ConnectedComponents.mk x = ConnectedComponents.mk y :=
    H.injective (Subsingleton.elim _ _)
  let : PreconnectedSpace Q := preconnectedSpace_iff_connectedComponent.mpr (fun x => by
    apply eq_univ_of_forall
    intro y
    exact ConnectedComponents.coe_eq_coe'.mp (ctp y x))
  obtain ⟨z⟩ := (inferInstance : Nonempty (Q ∪ ⋃ i, D i : Set V4))
  obtain ⟨x, _⟩ := ConnectedComponents.surjective_coe (H.symm (ConnectedComponents.mk z))
  let : Nonempty Q := ⟨x⟩
  let : ConnectedSpace Q := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  exact isConnected_iff_connectedSpace.mpr (show ConnectedSpace Q from inferInstance)
end Geometry.aSp
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
end PoincareMT.aY.uY
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Sphere" => Geometry.aSp.sphere
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem uY.aaYw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    [SimplyConnectedSpace R]
    (P : uY e R j) (hR : Qc R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) : ¬ IsConnected P.vY := by
  intro hconn
  obtain ⟨C, _, rP⟩ := P.qLo
  obtain ⟨hc, _, _, adq, hcover, _⟩ := P.a9y hR hopen
  let : Nonempty Disk := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
  let : ConnectedSpace P.vY := isConnected_iff_connectedSpace.mp hconn
  let : PathConnectedSpace P.vY := PathConnectedSpace.of_locallyPathConnectedSpace
  have abf : IsPathConnected P.vY :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have c4O (z : Disk × unitInterval) :
      (C z : X) ∈ P.vY ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [← rP]
    exact ⟨fun hz => adq.subset ⟨(C z).property, hz⟩,
      fun hz => (adq.symm.subset hz).2⟩
  have hno := Poincare.Topology.aaYf
    hc.isClosed (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    abf C c4O
  change ¬ SimplyConnectedSpace (P.vY ∪ P.wR : Set X) at hno
  rw [union_comm, hcover] at hno
  exact hno inferInstance
theorem uY.aaYx
    {ι : Type*} {e : ι → Qa V3 V3} {j : V2 → V3}
    (P : uY e (closedBall (0 : V3) 1) j)
    (hopen : IsOpen ((Subtype.val : closedBall (0 : V3) 1 → V3) ⁻¹' P.acw))
    (hPL : j3 e P.vY) : ¬ IsConnected P.vY := by
  let : ContractibleSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  exact P.aaYw (isCompact_closedBall _ _) hopen hPL
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem j3.ds0
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R D : Set X}
    (hR : Qc R) (aZc : j3 e R) (bjI : j3 e D)
    (hDR : D ⊆ interior R) :
    Qc (R ∩ (interior D)ᶜ) ∧ j3 e (R ∩ (interior D)ᶜ) ∧
      (R ∩ (interior D)ᶜ) ∪ D = R ∧
      (R ∩ (interior D)ᶜ) ∩ D = frontier D ∧
      frontier (R ∩ (interior D)ᶜ) = frontier D ∪ frontier R := by
  obtain ⟨hop, cW⟩ := bjI.compl_interior
  have hbound : frontier (interior D)ᶜ ⊆ interior R := by
    rw [cW]
    exact bjI.closed.frontier_subset.trans hDR
  have abY : frontier R ⊆ (interior D)ᶜ := by
    intro x hx hxD
    exact hx.2 (hDR (interior_subset hxD))
  refine ⟨hR.inter_right isOpen_interior.isClosed_compl,
    aZc.kbS hop hbound, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · exact union_subset inter_subset_left (hDR.trans interior_subset)
    · intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inr hxD
      · exact Or.inl ⟨hx, fun hi => hxD (interior_subset hi)⟩
  · rw [bjI.closed.frontier_eq]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩,
      fun hx => ⟨⟨interior_subset (hDR hx.1), hx.2⟩, hx.1⟩⟩
  · rw [f5F aZc.closed hop.closed hbound,
      cW, inter_eq_left.mpr abY]
theorem uY.qLP
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R H K L : Set X} {j : V2 → X}
    (P : uY e L j)
    (hR : IsCompact R) (aZc : j3 e R)
    (bjI : j3 e (K ∪ P.wR)) (hKR : K ⊆ interior R)
    (hL : L = H ∩ (interior K)ᶜ)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (cW : frontier (K ∪ P.wR) =
      (frontier K \ P.acw) ∪ P.agy) :
    let Q := R ∩ (interior (K ∪ P.wR))ᶜ
    interior (K ∪ P.wR) = interior K ∪ P.acw ∧
    Q = (R ∩ (interior K)ᶜ) \ P.acw ∧
    IsCompact Q ∧ j3 e Q ∧
    Q ∪ (K ∪ P.wR) = R ∧
    Q ∩ (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy ∧
    frontier Q = ((frontier K \ P.acw) ∪ P.agy) ∪ frontier R ∧
    Q ∪ P.wR = R ∩ (interior K)ᶜ ∧
    Q ∩ P.wR = P.agy := by
  have c4q : P.wR ⊆ interior R := by
    rintro x ⟨z, hz, rfl⟩
    exact cQ ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have qLQ : P.wR ⊆ (interior K)ᶜ := by
    intro x hx
    exact (hL.subset (P.mDl hx)).2
  have fsH : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have rP : P.agy = P.wR \ P.acw :=
    P.b7A.symm
  have lU : interior (K ∪ P.wR) = interior K ∪ P.acw := by
    apply Subset.antisymm
    · intro x hx
      rcases (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed.interior_union_right hx with
        hxK | hxS
      · exact Or.inl hxK
      · by_cases xQ : x ∈ P.acw
        · exact Or.inr xQ
        · have hxF : x ∈ frontier (K ∪ P.wR) :=
            cW.symm.subset (Or.inr (rP.symm.subset ⟨hxS, xQ⟩))
          exact False.elim (hxF.2 hx)
    · apply union_subset (interior_mono subset_union_left)
      intro x hx
      apply (mem_interior_iff_notMem_frontier
        (show x ∈ K ∪ P.wR from Or.inr (fsH hx))).mpr
      rw [cW]
      rintro (hxK | hxE)
      · exact hxK.2 hx
      · exact (rP.subset hxE).2 hx
  have aoW : R ∩ (interior (K ∪ P.wR))ᶜ =
      (R ∩ (interior K)ᶜ) \ P.acw := by
    rw [lU]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_sdiff, not_or]
    tauto
  obtain ⟨bGq, akn, dAx, aph, bd0⟩ :=
    aZc.ds0 hR bjI (union_subset hKR c4q)
  refine ⟨lU, aoW, bGq, akn, dAx, aph.trans cW,
    bd0.trans (congrArg (fun S => S ∪ frontier R) cW), ?_, ?_⟩
  · rw [aoW]
    apply Subset.antisymm
    · exact union_subset sdiff_subset (fun x hx => ⟨interior_subset (c4q hx), qLQ hx⟩)
    · intro x hx
      by_cases xQ : x ∈ P.acw
      · exact Or.inr (fsH xQ)
      · exact Or.inl ⟨hx, xQ⟩
  · rw [aoW, rP]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩,
      fun hx => ⟨⟨⟨interior_subset (c4q hx.1), qLQ hx.1⟩, hx.2⟩, hx.1⟩⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem aaml
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qc R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) {a b : X}
    (ha : a ∈ P.adB false) (hb : b ∈ P.adB true) :
    ∃ G : uY e (connectedComponentIn R a) j,
      G.map = P.map ∧ G.wR = P.wR ∧ G.acw = P.acw ∧
      G.agy = P.agy ∧ (∀ i, G.adB i = P.adB i) ∧
      Qc (connectedComponentIn R a) ∧ j3 e (connectedComponentIn R a) ∧
      IsOpen ((Subtype.val : connectedComponentIn R a → X) ⁻¹' G.acw) ∧
      Qc G.vY ∧ j3 e G.vY ∧
      G.vY = connectedComponentIn P.vY a ∪ connectedComponentIn P.vY b := by
  have haM : a ∈ P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1) :=
    image_mono (b7z false) ha
  have hMR : P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1) ⊆ R := by
    rintro x ⟨z, hz, rfl⟩
    exact P.inside hz
  have haR : a ∈ R := hMR haM
  have bNd : IsConnected (P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).image _ P.polyhedral.continuousOn
  have hMC : P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1) ⊆ connectedComponentIn R a :=
    bNd.isPreconnected.subset_connectedComponentIn haM hMR
  have a1D : Qc (connectedComponentIn R a) :=
    bnk hR haR
  have aXy := he.connectedComponentIn hR haR
  let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
  obtain ⟨U, hU, hCU⟩ := b2Z (connectedComponentIn_subset R a)
    (bNc haR)
  have bao : frontier (connectedComponentIn R a) = connectedComponentIn R a ∩ frontier R :=
    b20 hR.isClosed a1D.isClosed hU hCU
  let G : uY e (connectedComponentIn R a) j :=
    { map := P.map
      polyhedral := P.polyhedral
      injective := P.injective
      embedding := P.embedding
      inside := fun z hz => hMC (mem_image_of_mem P.map hz)
      central := P.central
      proper := fun z hz => by
        rw [bao]
        exact ⟨fun h => (P.proper z hz).mp h.2,
          fun h => ⟨hMC (mem_image_of_mem P.map hz), (P.proper z hz).mpr h⟩⟩ }
  let incl : connectedComponentIn R a → R := fun x =>
    ⟨x, connectedComponentIn_subset R a x.property⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have faY : IsOpen ((Subtype.val : connectedComponentIn R a → X) ⁻¹' G.acw) :=
    hopen.preimage hincl
  obtain ⟨bGq, _, _, aph, _, _⟩ := P.a9y hR hopen
  have iMa : G.vY = connectedComponentIn R a ∩ P.vY := by
    change connectedComponentIn R a \ P.acw = _
    ext x
    exact ⟨fun hx => ⟨hx.1, ⟨connectedComponentIn_subset R a hx.1, hx.2⟩⟩,
      fun hx => ⟨hx.1, hx.2.2⟩⟩
  have iIB : Qc G.vY := by
    rw [iMa]
    exact a1D.inter_right bGq.isClosed
  have cgl : G.vY ⊆ P.vY := by
    rw [iMa]
    exact inter_subset_right
  have aamm : IsOpen ((Subtype.val : P.vY → X) ⁻¹' G.vY) := by
    have heq : (Subtype.val : P.vY → X) ⁻¹' G.vY =
        (Subtype.val : P.vY → X) ⁻¹' U := by
      ext x
      rw [mem_preimage, iMa, mem_inter_iff]
      have hmem : (x : X) ∈ connectedComponentIn R a ↔ (x : X) ∈ U := by
        rw [hCU]
        exact and_iff_right (sdiff_subset x.property)
      exact ⟨fun h => hmem.mp h.1, fun h => ⟨hmem.mpr h, x.property⟩⟩
    rw [heq]
    exact hU.preimage continuous_subtype_val
  have anu := hPL.gQF cgl iIB.isClosed aamm
  have byT (i : Bool) : P.adB i ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases i
    · exact Or.inl hx
    · exact Or.inr hx
  have bwI : P.agy ⊆ connectedComponentIn P.vY a ∪
      connectedComponentIn P.vY b := by
    rw [P.aZb]
    exact union_subset_union
      ((P.bYy false).isPreconnected.subset_connectedComponentIn ha (byT false))
      ((P.bYy true).isPreconnected.subset_connectedComponentIn hb (byT true))
  have aamn : G.vY = connectedComponentIn P.vY a ∪
      connectedComponentIn P.vY b := by
    change connectedComponentIn R a \ P.acw = _
    rw [(P.fsF hR hopen hPL ha hb).1, union_sdiff_distrib,
      P.b7A]
    have kO : (connectedComponentIn P.vY a ∪
        connectedComponentIn P.vY b) \ P.acw =
        connectedComponentIn P.vY a ∪ connectedComponentIn P.vY b := by
      apply sdiff_eq_left.mpr
      apply disjoint_left.mpr
      rintro x (hx | hx) ho
      · exact (connectedComponentIn_subset _ _ hx).2 ho
      · exact (connectedComponentIn_subset _ _ hx).2 ho
    rw [kO, union_eq_left.mpr bwI]
  exact ⟨G, rfl, rfl, rfl, rfl, fun _ => rfl, a1D, aXy, faY,
    iIB, anu, aamn⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem aaOh
    {E : Type*} [Qe E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (hB : c8 V3 B S)
    (H : Ann ≃ₜ A) (hH : H.f8) (hAS : A ⊆ S) :
    ∃ (d r : Bool → Set E) (P : B ≃ₜ (d false ×ˢ I : Set (E × ℝ))),
      (∀ i, c8 P2 (d i) (r i) ∧ d i ⊆ S ∧
        d i ∩ A = r i ∧ r i = (fun z : Ann => (H z : E)) ''
          {z | depth 8 z = if i then 1 else -1}) ∧
      Disjoint (d true) (d false) ∧ (d true ∪ d false) ∪ A = S ∧
      P.f8 ∧
      (∀ i (x : B), (x : E) ∈ d i ↔
        (P x : E × ℝ) ∈ d false ×ˢ {if i then (1 : ℝ) else 0}) ∧
      (∀ x : B, (x : E) ∈ A ↔ (P x : E × ℝ) ∈ r false ×ˢ I) ∧
      ∀ z : Ann, (P ⟨H z, hB.1 (hAS (H z).property)⟩ : E × ℝ).2 =
        (depth 8 (z : P2) + 1) / 2 := by
  obtain ⟨d,r,hd,hdis,hcover⟩ := aaOi hB H hH hAS
  obtain ⟨e,he,frQ,a5D⟩ :=
    qVF H hH r (fun i => (hd i).2.2.2)
  have hbound : S = A ∪ (d false ∪ d true) := by
    rw [← hcover]
    ac_rfl
  have hB' : c8 V3 B (A ∪ (d false ∪ d true)) := hbound ▸ hB
  obtain ⟨P,hP,aas,hPc,hPa⟩ := hB'.mLp d r
    (fun i => (hd i).1) (fun i => (hd i).2.2.1) hdis e he frQ
  refine ⟨d,r,P,hd,hdis,hcover,hP,hPc,hPa,?_⟩
  intro z
  have hvalue := congrArg Prod.snd (aas (H z))
  change (P ⟨H z, hB.1 (hAS (H z).property)⟩ : E × ℝ).2 = (e (H z) : E × ℝ).2 at hvalue
  rw [hvalue, a5D, H.symm_apply_apply]
theorem aaMN
    {E : Type*} [Qe E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (hB : c8 V3 B S)
    (H : Ann ≃ₜ A) (hH : H.f8) (hAS : A ⊆ S) :
    ∃ (d r : Bool → Set E) (P : B ≃ₜ (d false ×ˢ I : Set (E × ℝ))),
      (∀ i, c8 P2 (d i) (r i) ∧ d i ⊆ S ∧
        d i ∩ A = r i ∧ r i = (fun z : Ann => (H z : E)) ''
          {z | depth 8 z = if i then 1 else -1}) ∧
      Disjoint (d true) (d false) ∧ (d true ∪ d false) ∪ A = S ∧
      P.f8 ∧
      (∀ i (x : B), (x : E) ∈ d i ↔
        (P x : E × ℝ) ∈ d false ×ˢ {if i then (1 : ℝ) else 0}) ∧
      ∀ x : B, (x : E) ∈ A ↔ (P x : E × ℝ) ∈ r false ×ˢ I := by
  obtain ⟨d, r, P, hd, hdis, hcover, hP, hPc, hPa, _⟩ :=
    aaOh hB H hH hAS
  exact ⟨d, r, P, hd, hdis, hcover, hP, hPc, hPa⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaHB
    {X : Type*} [Qb X] {R S : Set X}
    {d r : Set P2} (hd : c8 P2 d r)
    {q k : P2 → X} (hqi : InjOn q d) (hki : InjOn k d)
    (H : C(I × d,R))
    (hH0 : ∀ z : d,(H (0,z) : X)=q z)
    (hH1 : ∀ z : d,(H (1,z) : X)=k z)
    (dso : ∀ (t : I) (z : d),(H (t,z) : X) ∈ S ↔ (z : P2) ∈ r) :
    ∃ gamma delta : C(Rim,↥(S ∩ R)),
      Function.Injective gamma ∧ Function.Injective delta ∧
      range (fun z => (gamma z : X)) = q '' r ∧
      range (fun z => (delta z : X)) = k '' r ∧
      gamma.Homotopic delta := by
  have hstd : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨A,hA,hAr⟩ := hstd.buh hd
  let a : C(Rim,d) := ⟨fun z => A ⟨z,sphere_subset_closedBall z.property⟩,
    A.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hai : Function.Injective a := by
    intro z w hh
    have heq := A.injective hh
    exact Subtype.ext (congrArg (fun x : Disk => (x : V2)) heq)
  have har (z : Rim) : (a z : P2) ∈ r := (hAr _).mp z.property
  have jUm : range (fun z => (a z : P2)) = r := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩; exact har z
    · intro x hx
      let y : d := ⟨x,hd.1 hx⟩
      have hy : (A.symm y : V2) ∈ Rim := (hAr _).mpr (by
        rw [A.apply_symm_apply]; exact hx)
      refine ⟨⟨A.symm y,hy⟩,?_⟩
      exact congrArg Subtype.val (A.apply_symm_apply y)
  let T : C(I × Rim,↥(S ∩ R)) := ⟨fun z =>
    ⟨H (z.1,a z.2),(dso z.1 (a z.2)).mpr (har z.2),(H (z.1,a z.2)).property⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (a.continuous.comp continuous_snd)))).subtype_mk _⟩
  let gamma : C(Rim,↥(S ∩ R)) := ⟨fun z => T (0,z),
    T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let delta : C(Rim,↥(S ∩ R)) := ⟨fun z => T (1,z),
    T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzero (z : Rim) : (gamma z : X)=q (a z) := hH0 (a z)
  have hone (z : Rim) : (delta z : X)=k (a z) := hH1 (a z)
  refine ⟨gamma,delta,?_,?_,?_,?_,?_⟩
  · intro z w hh
    apply hai
    apply Subtype.ext
    exact hqi (a z).property (a w).property
      ((hzero z).symm.trans ((congrArg Subtype.val hh).trans (hzero w)))
  · intro z w hh
    apply hai
    apply Subtype.ext
    exact hki (a z).property (a w).property
      ((hone z).symm.trans ((congrArg Subtype.val hh).trans (hone w)))
  · apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩; exact ⟨a z,har z,(hzero z).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := jUm.symm.subset hx
      exact ⟨z,(hzero z).trans (congrArg q hz)⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩; exact ⟨a z,har z,(hone z).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := jUm.symm.subset hx
      exact ⟨z,(hone z).trans (congrArg k hz)⟩
  · exact ⟨{
      toContinuousMap := T
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
def b7K (p : P2) : C3 :=
  ((2 * p.2 + 1, |2 * p.2 + 1|), p.1)
def cEm (t : ℝ) (p : P2) : C3 :=
  ((2 * p.2 + 1, (1-t) * |2 * p.2 + 1| + t), p.1)
theorem aaIe : Continuous (fun z : ℝ × P2 => cEm z.1 z.2) := by
  unfold cEm
  fun_prop
theorem ke0 (t : I) : MapsTo (cEm t) (aow false) iG := by
  intro p hp
  have hx : -1 ≤ 2*p.2+1 ∧ 2*p.2+1 ≤ 1 := by
    constructor <;> linarith [hp.2.1,hp.2.2]
  have ha : |2*p.2+1| ≤ 1 := abs_le.mpr hx
  have hnon := abs_nonneg (2*p.2+1)
  have ht := t.property
  change ((-1 ≤ 2*p.2+1 ∧ 2*p.2+1 ≤ 1) ∧
    (-1 ≤ (1-(t:ℝ))*|2*p.2+1|+(t:ℝ) ∧
      (1-(t:ℝ))*|2*p.2+1|+(t:ℝ) ≤ 1)) ∧ p.1 ∈ I
  exact ⟨⟨hx,by
    constructor
    · nlinarith [ht.1,ht.2,mul_nonneg (sub_nonneg.mpr ht.2) hnon]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]⟩,hp.1⟩
theorem gSw (p : P2) : cEm 0 p = b7K p := by
  simp [cEm,b7K]
theorem aaIf (p : P2) : cEm 1 p = bNn p := by
  simp [cEm,ftU]
theorem aaIg (t u : ℝ) : cEm t (u,-1) = ((-1,1),u) := by
  norm_num [cEm]
theorem aaIh (t u : ℝ) : cEm t (u,0) = ((1,1),u) := by
  simp [cEm]
theorem qTI (t : ℝ) (p : P2) (hp : p.2 = 0 ∨ p.2 = -1) :
    cEm t p = bNn p := by
  rcases hp with hp | hp
  · have heq : p = (p.1,0) := Prod.ext rfl hp
    rw [heq,aaIh,ftU]
    norm_num
  · have heq : p = (p.1,-1) := Prod.ext rfl hp
    rw [heq,aaIg,ftU]
    norm_num
theorem aaIi :
    b7K '' aow false =
      (fun p : P2 => ((p.2,-p.2),p.1)) '' (I ×ˢ Icc (-1 : ℝ) 0) ∪
      (fun p : P2 => ((p.2,p.2),p.1)) '' (I ×ˢ Icc (0 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    have hx : -1 ≤ 2*p.2+1 ∧ 2*p.2+1 ≤ 1 := by
      constructor <;> linarith [hp.2.1,hp.2.2]
    by_cases h : 2*p.2+1 ≤ 0
    · exact Or.inl ⟨(p.1,2*p.2+1),⟨hp.1,hx.1,h⟩,by
        simp [b7K,abs_of_nonpos h]⟩
    · exact Or.inr ⟨(p.1,2*p.2+1),⟨hp.1,le_of_not_ge h,hx.2⟩,by
        simp [b7K,abs_of_nonneg (le_of_not_ge h)]⟩
  · rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · refine ⟨(p.1,(p.2-1)/2),⟨hp.1,?_⟩,?_⟩
      · change -1 ≤ (p.2-1)/2 ∧ (p.2-1)/2 ≤ 0
        constructor <;> linarith [hp.2.1,hp.2.2]
      · have hx : 2*((p.2-1)/2)+1 = p.2 := by ring
        simp [b7K,hx,abs_of_nonpos hp.2.2]
    · refine ⟨(p.1,(p.2-1)/2),⟨hp.1,?_⟩,?_⟩
      · change -1 ≤ (p.2-1)/2 ∧ (p.2-1)/2 ≤ 0
        constructor <;> linarith [hp.2.1,hp.2.2]
      · have hx : 2*((p.2-1)/2)+1 = p.2 := by ring
        simp [b7K,hx,abs_of_nonneg hp.2.1]
theorem aaIj : Function.Injective b7K := by
  intro p q hpq
  have ht := congrArg Prod.snd hpq
  have hu := congrArg (fun z : C3 => z.1.1) hpq
  apply Prod.ext ht
  change 2*p.2+1 = 2*q.2+1 at hu
  linarith
theorem ke1 : MapsTo b7K (aow false) iG := by
  intro p hp
  rw [←gSw]
  exact ke0 ⟨0,by norm_num⟩ hp
theorem aaIk
    {X F : Type*} {c : P2 → F} {B S : Set F} {f : F → X} {τ : C3 → X}
    (hc : MapsTo c source S) (hci : InjOn c source) (hB : B ⊆ S) (hfi : InjOn f S)
    (aIF : B ∩ (c '' aow true) = c '' arm 1)
    (p8 : ∀ p ∈ source,f (c p) = τ ((p.2,p.2),p.1))
    {T : Set X} (hBT : Disjoint (f '' B) T)
    (hA : ∀ z ∈ iG,τ z ∈ f '' S ↔ z.1.2 = z.1.1)
    (hT : ∀ z ∈ iG,τ z ∈ T ↔ z.1.2 = -z.1.1) :
    (∀ p ∈ aow false,τ (bNn p) ∈ f '' B ↔ p.2 = 0) ∧
    (∀ p ∈ aow false,τ (b7K p) ∈ f '' B ↔ p.2 = 0) := by
  have acH (u : ℝ) (hu : u ∈ I) : τ ((1,1),u) ∈ f '' B := by
    have hb : c (u,1) ∈ B := (aIF.superset ⟨(u,1),⟨hu,rfl⟩,rfl⟩).1
    exact ⟨c (u,1),hb,p8 (u,1) ⟨hu,by norm_num⟩⟩
  constructor
  · intro p hp
    constructor
    · intro hb
      have hx := (hA _ (dIh hp)).mp (image_mono hB hb)
      change 1 = 2*p.2+1 at hx
      linarith
    · intro hp0
      simpa only [ftU,hp0,mul_zero,zero_add] using acH p.1 hp.1
  · intro p hp
    constructor
    · intro hb
      have hx : -1 ≤ 2*p.2+1 ∧ 2*p.2+1 ≤ 1 := by
        constructor <;> linarith [hp.2.1,hp.2.2]
      by_cases hs : 2*p.2+1 ≤ 0
      · have ht : τ (b7K p) ∈ T :=
          (hT _ (ke1 hp)).mpr (abs_of_nonpos hs)
        exact (Set.disjoint_left.mp hBT hb ht).elim
      · have hpos : 0 ≤ 2*p.2+1 := le_of_not_ge hs
        have hsource : (p.1,2*p.2+1) ∈ source := ⟨hp.1,hx⟩
        have hvalue : f (c (p.1,2*p.2+1)) = τ (b7K p) := by
          simpa only [b7K,abs_of_nonneg hpos] using p8 _ hsource
        obtain ⟨b,hbB,hbeq⟩ := hb
        have heq := hfi (hB hbB) (hc hsource) (hbeq.trans hvalue.symm)
        have hcb : c (p.1,2*p.2+1) ∈ B := heq ▸ hbB
        have aaIl := aIF.subset ⟨hcb,⟨(p.1,2*p.2+1),⟨hp.1,hpos,hx.2⟩,rfl⟩⟩
        obtain ⟨q,hq,hqe⟩ := aaIl
        have aWh : q ∈ source := b7L true hq
        have hpq := congrArg Prod.snd (hci aWh hsource hqe)
        have mwX : q.2 = 1 := hq.2
        change q.2 = 2*p.2+1 at hpq
        linarith
    · intro hp0
      simpa only [b7K,hp0,mul_zero,zero_add,abs_one] using acH p.1 hp.1
theorem aaIm
    {X E : Type*} {c : P2 → E} {C S : Set E} {f : E → X} {τ : C3 → X}
    (hc : MapsTo c source S) (hci : InjOn c source) (hC : C ⊆ S) (hfi : InjOn f S)
    (kS : C ∩ (c '' aow false) = c '' arm (-1))
    (p8 : ∀ p ∈ source,f (c p) = τ ((p.2,-p.2),p.1))
    (hT : ∀ z ∈ iG,τ z ∈ f '' S ↔ z.1.2 = -z.1.1) :
    (∀ p ∈ aow false,τ (bNn p) ∈ f '' C ↔ p.2 = -1) ∧
    (∀ p ∈ aow false,τ (b7K p) ∈ f '' C ↔ p.2 = -1) := by
  have acH (u : ℝ) (hu : u ∈ I) : τ ((-1,1),u) ∈ f '' C := by
    have hb : c (u,-1) ∈ C := (kS.superset ⟨(u,-1),⟨hu,rfl⟩,rfl⟩).1
    exact ⟨c (u,-1),hb,by simpa using p8 (u,-1) ⟨hu,by norm_num⟩⟩
  constructor
  · intro p hp
    constructor
    · intro hb
      have hx := (hT _ (dIh hp)).mp (image_mono hC hb)
      change 1 = -(2*p.2+1) at hx
      linarith
    · intro hp0
      simpa only [ftU,hp0,show 2*(-1:ℝ)+1 = -1 by norm_num] using acH p.1 hp.1
  · intro p hp
    constructor
    · intro hb
      have hx : -1 ≤ 2*p.2+1 ∧ 2*p.2+1 ≤ 1 := by
        constructor <;> linarith [hp.2.1,hp.2.2]
      have adH := (hT _ (ke1 hp)).mp (image_mono hC hb)
      change |2*p.2+1| = -(2*p.2+1) at adH
      have hneg : 2*p.2+1 ≤ 0 := by linarith [abs_nonneg (2*p.2+1)]
      have hsource : (p.1,2*p.2+1) ∈ source := ⟨hp.1,hx⟩
      have hvalue : f (c (p.1,2*p.2+1)) = τ (b7K p) := by
        simpa only [b7K,abs_of_nonpos hneg] using p8 _ hsource
      obtain ⟨b,hbC,hbeq⟩ := hb
      have heq := hfi (hC hbC) (hc hsource) (hbeq.trans hvalue.symm)
      have hcb : c (p.1,2*p.2+1) ∈ C := heq ▸ hbC
      obtain ⟨q,hq,hqe⟩ := kS.subset
        ⟨hcb,⟨(p.1,2*p.2+1),⟨hp.1,hx.1,hneg⟩,rfl⟩⟩
      have aWh : q ∈ source := b7L false hq
      have hpq := congrArg Prod.snd (hci aWh hsource hqe)
      have mwX : q.2 = -1 := hq.2
      change q.2 = 2*p.2+1 at hpq
      linarith
    · intro hp0
      simpa only [b7K,hp0,show 2*(-1:ℝ)+1 = -1 by norm_num,
        abs_neg,abs_one] using acH p.1 hp.1
theorem aaIn
    {X E F : Type*} {c₀ : P2 → E} {c₁ : P2 → F}
    {f₀ : E → X} {f₁ : F → X} {τ : C3 → X}
    (f7h : ∀ p ∈ source,f₀ (c₀ p) = τ ((p.2,-p.2),p.1))
    (dYc : ∀ p ∈ source,f₁ (c₁ p) = τ ((p.2,p.2),p.1)) :
    τ '' (b7K '' aow false) =
      f₀ '' (c₀ '' aow false) ∪ f₁ '' (c₁ '' aow true) := by
  rw [aaIi,image_union,←image_comp,←image_comp,
    ←image_comp,←image_comp]
  congr 1
  · exact image_congr (fun p hp => (f7h p (bNo false hp)).symm)
  · exact image_congr (fun p hp => (dYc p (bNo true hp)).symm)
theorem aaIo
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {τ : C3 → X} (hτ : ContinuousOn τ iG) (hτi : InjOn τ iG)
    {B R : Set X} (hB : IsCompact B) (hBR : B ⊆ R) (hR : MapsTo τ iG R)
    (cW : ∀ z ∈ iG,τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (dxS : ∀ p ∈ aow false,τ (bNn p) ∈ B → p.2 = 0 ∨ p.2 = -1)
    (dzf : ∀ p ∈ aow false,τ (b7K p) ∈ B → p.2 = 0 ∨ p.2 = -1) :
    let Y := B ∪ τ '' (bNn '' aow false)
    ∃ H : C(I × ↥Y,X),
      (∀ z : Y,H (⟨1,by norm_num⟩,z) = z) ∧
      (∀ z,H z ∈ R) ∧
      (∀ z,H z ∈ frontier R ↔ (z.2:X) ∈ frontier R) ∧
      (∀ z,(z.2:X) ∈ B → H z = z.2) ∧
      (∀ t : I,∀ p : aow false,
        H (t,⟨τ (bNn p),Or.inr ⟨_,⟨p,p.property,rfl⟩,rfl⟩⟩) =
          τ (cEm t p)) ∧
      Function.Injective (fun z : Y => H (⟨0,by norm_num⟩,z)) ∧
      Set.range (fun z : Y => H (⟨0,by norm_num⟩,z)) =
        B ∪ τ '' (b7K '' aow false) := by
  classical
  let A := aow false
  let c : A → X := fun p => τ (bNn p)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hc : Continuous c := by
    apply hτ.comp_continuous
    · exact bNn.continuous.comp continuous_subtype_val
    · exact fun p => dIh p.property
  have hci : Function.Injective c := by
    intro p q hpq
    exact Subtype.ext (qTJ
      (hτi (dIh p.property) (dIh q.property) hpq))
  let T := Set.range c
  have hTc : IsCompact T := isCompact_range hc
  let J : A ≃ₜ T := (hc.isClosedEmbedding hci).isEmbedding.toHomeomorph
  have hJ (p : A) : (J p : X) = c p := rfl
  have hJT (z : T) : c (J.symm z) = z :=
    congrArg Subtype.val (J.apply_symm_apply z)
  have hT : T = τ '' (bNn '' A) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,⟨p,p.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  let Y := B ∪ T
  let L : Set (I × Y) := {z | (z.2:X) ∈ B}
  let K : Set (I × Y) := {z | (z.2:X) ∈ T}
  let H : I × Y → X := fun z => if hz : (z.2:X) ∈ T then
    τ (cEm z.1 (J.symm ⟨z.2,hz⟩)) else z.2
  have hHK (z : I × Y) (hz : z ∈ K) :
      H z = τ (cEm z.1 (J.symm ⟨z.2,hz⟩)) := by
    exact dif_pos hz
  have hHL (z : I × Y) (hz : z ∈ L) : H z = z.2 := by
    dsimp only [H]
    split_ifs with ht
    · let p := J.symm ⟨z.2,ht⟩
      have hv := hJT ⟨z.2,ht⟩
      change τ (bNn p) = (z.2:X) at hv
      have hp := dxS p p.property (hv.symm ▸ hz)
      change τ (cEm z.1 p) = (z.2:X)
      rw [qTI _ _ hp]
      exact hv
    · rfl
  have hcK : ContinuousOn H K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun z : K => τ (cEm z.val.1
        (J.symm ⟨z.val.2,z.property⟩))) := by
      apply hτ.comp_continuous
      · exact aaIe.comp (show Continuous
          (fun z : K => ((z.val.1:ℝ),(J.symm ⟨z.val.2,z.property⟩:P2))) by fun_prop)
      · intro z
        exact ke0 z.val.1 (J.symm ⟨z.val.2,z.property⟩).property
    exact hv.congr (fun z => (hHK z z.property).symm)
  have hcL : ContinuousOn H L := by
    have hv : Continuous (fun z : I × Y => (z.2:X)) := by fun_prop
    exact hv.continuousOn.congr (fun z hz => hHL z hz)
  have hLK : L ∪ K = univ := by
    ext z
    simp only [mem_union,mem_univ,iff_true]
    exact z.2.property
  have hH : Continuous H := by
    have hh := hcL.union_of_isClosed hcK
      (hB.isClosed.preimage (by fun_prop)) (hTc.isClosed.preimage (by fun_prop))
    rw [hLK] at hh
    exact continuousOn_univ.mp hh
  have hval (t : I) (p : A) :
      H (t,⟨c p,Or.inr ⟨p,rfl⟩⟩) = τ (cEm t p) := by
    rw [hHK _ (show c p ∈ T from ⟨p,rfl⟩)]
    have hp : (⟨c p,⟨p,rfl⟩⟩ : T) = J p := Subtype.ext rfl
    rw [hp,J.symm_apply_apply]
  have bx7 (z : Y) (hz : H (⟨0,by norm_num⟩,z) ∈ B) :
      H (⟨0,by norm_num⟩,z) = z := by
    by_cases ht : (z:X) ∈ T
    · let p := J.symm ⟨z,ht⟩
      have hzv := hHK (⟨0,by norm_num⟩,z) ht
      rw [gSw] at hzv
      have hp := dzf p p.property (hzv ▸ hz)
      rw [hHK _ ht,qTI _ _ hp]
      have hv := hJT ⟨z,ht⟩
      change τ (bNn p) = (z:X) at hv
      exact hv
    · exact hHL _ (z.property.resolve_right ht)
  have hHi : Function.Injective (fun z : Y => H (⟨0,by norm_num⟩,z)) := by
    intro z w hzw
    change H (⟨0,by norm_num⟩,z) = H (⟨0,by norm_num⟩,w) at hzw
    by_cases hz : (z:X) ∈ T
    · by_cases hw : (w:X) ∈ T
      · rw [hHK _ hz,hHK _ hw,gSw,gSw] at hzw
        have hp := aaIj
          (hτi (ke1 (J.symm ⟨z,hz⟩).property)
            (ke1 (J.symm ⟨w,hw⟩).property) hzw)
        exact Subtype.ext (congrArg (fun x : T => (x:X))
          (J.symm.injective (Subtype.ext hp)))
      · have hwB : (w:X) ∈ B := w.property.resolve_right hw
        have hh : H (⟨0,by norm_num⟩,z) ∈ B := by rw [hzw,hHL _ hwB]; exact hwB
        exact Subtype.ext ((bx7 z hh).symm.trans (hzw.trans (hHL _ hwB)))
    · have hzB : (z:X) ∈ B := z.property.resolve_right hz
      have hh : H (⟨0,by norm_num⟩,w) ∈ B := by rw [←hzw,hHL _ hzB]; exact hzB
      exact Subtype.ext ((hHL _ hzB).symm.trans (hzw.trans (bx7 w hh)))
  have himage : Set.range (fun z : Y => H (⟨0,by norm_num⟩,z)) =
      B ∪ τ '' (b7K '' A) := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      change H (⟨0,by norm_num⟩,z) ∈ _
      by_cases ht : (z:X) ∈ T
      · rw [hHK _ ht,gSw]
        exact Or.inr ⟨_,⟨_,(J.symm ⟨z,ht⟩).property,rfl⟩,rfl⟩
      · rw [hHL _ (z.property.resolve_right ht)]
        exact Or.inl (z.property.resolve_right ht)
    · rintro z (hz | ⟨_,⟨p,hp,rfl⟩,rfl⟩)
      · exact ⟨⟨z,Or.inl hz⟩,hHL _ hz⟩
      · exact ⟨⟨c ⟨p,hp⟩,Or.inr ⟨⟨p,hp⟩,rfl⟩⟩,
          (hval ⟨0,by norm_num⟩ ⟨p,hp⟩).trans (congrArg τ (gSw p))⟩
  have hout : ∃ G : C(I × Y,X),
      (∀ z : Y,G (⟨1,by norm_num⟩,z) = z) ∧
      (∀ z,G z ∈ R) ∧
      (∀ z,G z ∈ frontier R ↔ (z.2:X) ∈ frontier R) ∧
      (∀ z,(z.2:X) ∈ B → G z = z.2) ∧
      (∀ t : I,∀ p : A,G (t,⟨c p,Or.inr ⟨p,rfl⟩⟩) = τ (cEm t p)) ∧
      Function.Injective (fun z : Y => G (⟨0,by norm_num⟩,z)) ∧
      Set.range (fun z : Y => G (⟨0,by norm_num⟩,z)) = B ∪ τ '' (b7K '' A) := by
    refine ⟨⟨H,hH⟩,?_,?_,?_,hHL,hval,hHi,himage⟩
    · intro z
      change H (⟨1,by norm_num⟩,z) = (z:X)
      by_cases hz : (z:X) ∈ T
      · rw [hHK _ hz,aaIf]
        exact hJT ⟨z,hz⟩
      · exact hHL _ (z.property.resolve_right hz)
    · intro z
      change H z ∈ R
      by_cases hz : (z.2:X) ∈ T
      · rw [hHK _ hz]
        exact hR (ke0 z.1 (J.symm ⟨z.2,hz⟩).property)
      · rw [hHL _ (z.2.property.resolve_right hz)]
        exact hBR (z.2.property.resolve_right hz)
    · intro z
      change H z ∈ frontier R ↔ (z.2:X) ∈ frontier R
      by_cases hz : (z.2:X) ∈ T
      · rw [hHK _ hz,cW _ (ke0 z.1 (J.symm ⟨z.2,hz⟩).property)]
        exact (cW _ (dIh (J.symm ⟨z.2,hz⟩).property)).symm.trans
          (Iff.of_eq (congrArg (fun x : X => x ∈ frontier R) (hJT ⟨z.2,hz⟩)))
      · rw [hHL _ (z.2.property.resolve_right hz)]
  obtain ⟨G,hG1,hGR,bpx,hGB,axV,hGi,a15⟩ := hout
  let Y' := B ∪ τ '' (bNn '' aow false)
  have hYY : Y' = Y := congrArg (B ∪ ·) hT.symm
  let L : Y' ≃ₜ Y := Homeomorph.setCongr hYY
  let F : C(I × Y',X) := G.comp ⟨fun z => (z.1,L z.2),by fun_prop⟩
  refine ⟨F,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact hG1 (L z)
  · intro z
    exact hGR (z.1,L z.2)
  · intro z
    exact bpx (z.1,L z.2)
  · intro z hz
    exact hGB (z.1,L z.2) hz
  · intro t p
    exact axV t p
  · intro z w hzw
    exact L.injective (hGi hzw)
  · change Set.range ((fun z : Y => G (⟨0,by norm_num⟩,z)) ∘ L) = _
    rw [Set.range_comp,L.surjective.range_eq,Set.image_univ]
    exact a15
theorem aaIp
    {X E F : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] [TopologicalSpace F]
    {c₀ : P2 → E} {c₁ : P2 → F} {f₀ : E → X} {f₁ : F → X}
    {A C S₀ : Set E} {B D S₁ : Set F} {τ : C3 → X} {R : Set X}
    (hc₀ : MapsTo c₀ source S₀) (cUH : InjOn c₀ source)
    (hc₁ : MapsTo c₁ source S₁) (efv : InjOn c₁ source)
    (hAS : A ⊆ S₀) (hBS : B ⊆ S₁)
    (aLJ : C = A \ ((c₀ '' aow false) \ c₀ '' arm (-1)))
    (kF : c₀ '' aow false ⊆ A)
    (aIF : B ∩ (c₁ '' aow true) = c₁ '' arm 1)
    (hcover : (c₁ '' aow true) ∪ B = D)
    (a1D : IsCompact C) (hBcompact : IsCompact B)
    (hf₀ : ContinuousOn f₀ C) (hf₁ : ContinuousOn f₁ B)
    (bQT : InjOn f₀ S₀) (bK5 : InjOn f₁ S₁)
    (hCR : MapsTo f₀ C R) (hBR : MapsTo f₁ B R)
    (hτ : ContinuousOn τ iG) (hτi : InjOn τ iG) (hτR : MapsTo τ iG R)
    (a4U : ∀ z ∈ iG,τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (hA : ∀ z ∈ iG,τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (hT : ∀ z ∈ iG,τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (hBT : Disjoint (f₁ '' B) (f₀ '' S₀))
    (f7h : ∀ p ∈ source,f₀ (c₀ p) = τ ((p.2,-p.2),p.1))
    (dYc : ∀ p ∈ source,f₁ (c₁ p) = τ ((p.2,p.2),p.1)) :
    let Y := (f₁ '' B ∪ f₀ '' C) ∪ τ '' (bNn '' aow false)
    ∃ H : C(I × ↥Y,X),
      (∀ z : Y,H (⟨1,by norm_num⟩,z) = z) ∧
      (∀ z,H z ∈ R) ∧
      (∀ z,H z ∈ frontier R ↔ (z.2:X) ∈ frontier R) ∧
      (∀ z,(z.2:X) ∈ f₁ '' B ∪ f₀ '' C → H z = z.2) ∧
      Function.Injective (fun z : Y => H (⟨0,by norm_num⟩,z)) ∧
      Set.range (fun z : Y => H (⟨0,by norm_num⟩,z)) = f₀ '' A ∪ f₁ '' D := by
  have acH : c₀ '' arm (-1) ⊆ c₀ '' aow false := by
    apply image_mono
    intro p hp
    exact ⟨hp.1,by rw [show p.2 = -1 from hp.2]; norm_num⟩
  have kS : C ∩ (c₀ '' aow false) = c₀ '' arm (-1) := by
    rw [aLJ]
    ext x
    constructor
    · intro hx
      exact Classical.byContradiction (fun hn => hx.1.2 ⟨hx.2,hn⟩)
    · intro hx
      exact ⟨⟨kF (acH hx),fun hh => hh.2 hx⟩,acH hx⟩
  have hCS : C ⊆ S₀ := by rw [aLJ]; exact sdiff_subset.trans hAS
  have gSx : C ∪ (c₀ '' aow false) = A := by
    rw [aLJ]
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact kF hx
    · intro hx
      by_cases hh : x ∈ c₀ '' aow false
      · exact Or.inr hh
      · exact Or.inl ⟨hx,fun hn => hh hn.1⟩
  obtain ⟨dxS,dzf⟩ := aaIk hc₁ efv hBS bK5
    aIF dYc hBT hA hT
  obtain ⟨eWy,aaIq⟩ := aaIm hc₀ cUH hCS bQT
    kS f7h hT
  have htop (p : P2) (hp : p ∈ aow false)
      (hz : τ (bNn p) ∈ f₁ '' B ∪ f₀ '' C) : p.2 = 0 ∨ p.2 = -1 := by
    rcases hz with hz | hz
    · exact Or.inl ((dxS p hp).mp hz)
    · exact Or.inr ((eWy p hp).mp hz)
  have z8 (p : P2) (hp : p ∈ aow false)
      (hz : τ (b7K p) ∈ f₁ '' B ∪ f₀ '' C) : p.2 = 0 ∨ p.2 = -1 := by
    rcases hz with hz | hz
    · exact Or.inl ((dzf p hp).mp hz)
    · exact Or.inr ((aaIq p hp).mp hz)
  obtain ⟨H,hH1,hHR,bDZ,auH,_,hHi,bUh⟩ :=
    aaIo hτ hτi
      ((hBcompact.image_of_continuousOn hf₁).union (a1D.image_of_continuousOn hf₀))
      (union_subset hBR.image_subset hCR.image_subset) hτR a4U htop z8
  refine ⟨H,hH1,hHR,bDZ,auH,hHi,?_⟩
  rw [bUh,aaIn f7h dYc,
    ←gSx,←hcover,image_union,image_union]
  ext z
  simp only [mem_union]
  tauto
end PoincareMT.aY.dO.Annuli.cpf
end
section
open Set Topology
namespace PoincareMT.aY
theorem aaKl
    {E F X : Type*} [Qb E] [Qb F] [Qb X]
    {D q : Set E} {B r : Set F} {R : Set X} {f : E → X} {g : F → X}
    (hq : q ⊆ D) (hr : r ⊆ B) (hf : Qf f D)
    (hg : IsEmbedding (fun x : B => g x))
    (himage : f '' D ⊆ g '' B)
    (hfq : ∀ x ∈ q, f x ∈ frontier R)
    (hgr : ∀ x ∈ B, g x ∈ frontier R ↔ x ∈ r)
    (hne : ¬ ∃ G : C(D,frontier R),
      ∀ x : q, (G ⟨x,hq x.property⟩ : X) = f x) :
    ¬ ∃ G : C(B,frontier R),
      ∀ x : r, (G ⟨x,hr x.property⟩ : X) = g x := by
  let v : C(D, Set.range (fun x : B => g x)) := ⟨fun x =>
    ⟨f x, by
      obtain ⟨y,hy,heq⟩ := himage ⟨x,x.property,rfl⟩
      exact ⟨⟨y,hy⟩,heq⟩⟩, by
        apply Continuous.subtype_mk
        exact hf.domRestrict⟩
  let H : C(D,B) := (⟨hg.toHomeomorph.symm,hg.toHomeomorph.symm.continuous⟩ :
    C(Set.range (fun x : B => g x),B)).comp v
  have hH (x : D) : g (H x) = f x := by
    exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply (v x))
  rintro ⟨G,hG⟩
  refine hne ⟨G.comp H,?_⟩
  intro x
  let y : r := ⟨H ⟨x,hq x.property⟩,
    (hgr _ (H ⟨x,hq x.property⟩).property).mp
      ((hH ⟨x,hq x.property⟩).symm ▸ hfq x x.property)⟩
  exact (hG y).trans (hH ⟨x,hq x.property⟩)
theorem aaJM
    {E F X : Type*} [Qe E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qb X] [T2Space X]
    {D q : Set E} {B r : Set F} {Y R : Set X} {f : F → X} {v : E → X}
    (hD : c8 (ℝ × ℝ) D q) (hr : r ⊆ B)
    (hf : Qf f B) (hfq : ∀ x ∈ r,f x ∈ frontier R)
    (hv : Qf v D) (hvi : Set.InjOn v D) (bJC : v '' D = Y)
    (dIl : ∀ x ∈ D,v x ∈ frontier R ↔ x ∈ q)
    (H : C(↥(Icc (0 : ℝ) 1) × ↥Y,X))
    (hH1 : ∀ z : Y,H (⟨1,by norm_num⟩,z) = z)
    (bDZ : ∀ z,H z ∈ frontier R ↔ (z.2:X) ∈ frontier R)
    (hHi : Function.Injective (fun z : Y => H (⟨0,by norm_num⟩,z)))
    (himage : f '' B ⊆ Set.range (fun z : Y => H (⟨0,by norm_num⟩,z)))
    (hne : ¬ ∃ G : C(B,frontier R),∀ x : r,(G ⟨x,hr x.property⟩ : X) = f x) :
    ¬ ∃ G : C(D,frontier R),∀ x : q,(G ⟨x,hD.1 x.property⟩ : X) = v x := by
  classical
  let j : C(D,Y) := ⟨fun x => ⟨v x,bJC.subset ⟨x,x.property,rfl⟩⟩,by
    apply Continuous.subtype_mk
    exact hv.domRestrict⟩
  have hji : Function.Injective j := by
    intro x y hxy
    exact Subtype.ext (hvi x.property y.property (congrArg Subtype.val hxy))
  have hjs : Function.Surjective j := by
    intro y
    obtain ⟨x,hx,hxy⟩ := bJC.superset y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let G : C(↥(Icc (0 : ℝ) 1) × ↥D,X) := H.comp ⟨fun z => (z.1,j z.2),by fun_prop⟩
  let k : E → X := fun x => if hx : x ∈ D then G (⟨0,by norm_num⟩,⟨x,hx⟩) else v x
  have aCY (x : D) : k x = G (⟨0,by norm_num⟩,x) := dif_pos x.property
  have hkc : Continuous (fun x : D => k x) := by
    have hc : Continuous (fun x : D => G (⟨0,by norm_num⟩,x)) := by fun_prop
    exact hc.congr (fun x => (aCY x).symm)
  have hki : Function.Injective (fun x : D => k x) := by
    intro x y hxy
    change k x = k y at hxy
    rw [aCY x,aCY y] at hxy
    exact hji (hHi hxy)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have cLy := (hkc.isClosedEmbedding hki).isEmbedding
  have aMM : f '' B ⊆ k '' D := by
    intro x hx
    obtain ⟨z,hz⟩ := himage hx
    obtain ⟨y,hy⟩ := hjs z
    refine ⟨y,y.property,?_⟩
    rw [aCY]
    change H (⟨0,by norm_num⟩,j y) = x
    rw [hy]
    exact hz
  have aRx (x : E) (hx : x ∈ D) : k x ∈ frontier R ↔ x ∈ q := by
    rw [aCY ⟨x,hx⟩]
    exact (bDZ (⟨0,by norm_num⟩,j ⟨x,hx⟩)).trans (dIl x hx)
  have hnk := aaKl hr hD.1 hf cLy
    aMM hfq aRx hne
  have hk : Qf k D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hkc
  apply qUn hD
    hk hv
    (fun x hx => (aRx x (hD.1 hx)).mpr hx) G
    (fun x => (aCY x).symm) (fun x => hH1 (j x)) ?_ hnk
  intro z
  exact (bDZ (z.1,j z.2)).trans ((dIl z.2 z.2.property).trans
    (aRx z.2 z.2.property).symm)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaTH
    {T : Set ℝ} {a b c d x : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hab : Disjoint (Ioo a b) T) (hcd : Disjoint (Ioo c d) T)
    (hx : x ∈ Ioo a b ∩ Ioo c d) : a = c ∧ b = d := by
  have hac : a ≤ c := by
    by_contra h
    exact disjoint_left.mp hcd ⟨lt_of_not_ge h, hx.1.1.trans hx.2.2⟩ ha
  have hca : c ≤ a := by
    by_contra h
    exact disjoint_left.mp hab ⟨lt_of_not_ge h, hx.2.1.trans hx.1.2⟩ hc
  have hbd : b ≤ d := by
    by_contra h
    exact disjoint_left.mp hab ⟨hx.1.1.trans hx.2.2, lt_of_not_ge h⟩ hd
  have hdb : d ≤ b := by
    by_contra h
    exact disjoint_left.mp hcd ⟨hx.2.1.trans hx.1.2, lt_of_not_ge h⟩ hb
  exact ⟨le_antisymm hac hca,le_antisymm hbd hdb⟩
theorem qXM
    {E : Type*} (e : ℝ → E) (he : Function.Injective e) {T : Set E}
    {a b c d : ℝ} (ha : e a ∈ T) (hb : e b ∈ T) (hc : e c ∈ T) (hd : e d ∈ T)
    (hab : Disjoint (e '' Ioo a b) T) (hcd : Disjoint (e '' Ioo c d) T)
    (nZ : ((e '' Ioo a b) ∩ (e '' Ioo c d)).Nonempty) :
    e '' Icc a b = e '' Icc c d := by
  obtain ⟨y,⟨x,hx,rfl⟩,z,hz,hzx⟩ := nZ
  have bcz := he hzx
  subst z
  have h₁ : Disjoint (Ioo a b) (e ⁻¹' T) := disjoint_left.mpr
    (fun t ht hT => disjoint_left.mp hab (mem_image_of_mem e ht) hT)
  have h₂ : Disjoint (Ioo c d) (e ⁻¹' T) := disjoint_left.mpr
    (fun t ht hT => disjoint_left.mp hcd (mem_image_of_mem e ht) hT)
  obtain ⟨rfl,rfl⟩ := aaTH ha hb hc hd h₁ h₂ ⟨hx,hz⟩
  rfl
private theorem aaTI
    {E : Type*} [Qe E] [NormedSpace ℝ E]
    (e f : ℝ →ᴬ[ℝ] E) (rP : ({e 0,e 1} : Set E) = {f 0,f 1}) :
    (∀ t, f t = e t) ∨ (∀ t, f t = e (1-t)) := by
  have u7 (g : ℝ →ᴬ[ℝ] E) (t : ℝ) :
      g t = AffineMap.lineMap (g 0) (g 1) t := by
    have h := g.toAffineMap.apply_lineMap (0 : ℝ) (1 : ℝ) t
    simp only [AffineMap.lineMap_apply_ring,sub_zero,mul_one,mul_zero,zero_add] at h
    exact h
  rcases pair_eq_pair_iff.mp rP with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact Or.inl (fun t => by rw [u7 f,u7 e,h0,h1])
  · exact Or.inr (fun t => by rw [u7 f,u7 e,AffineMap.lineMap_apply_one_sub,h0,h1])
private theorem aaTJ {E : Type*} (e : ℝ → E) (c d : ℝ) :
    (fun t => e (1-t)) '' Icc c d = e '' Icc (1-d) (1-c) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by simp⟩
private theorem aaTK {E : Type*} (e : ℝ → E) (c d : ℝ) :
    (fun t => e (1-t)) '' Ioo c d = e '' Ioo (1-d) (1-c) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by simp⟩
theorem aaTL
    {E : Type*} [Qe E] [NormedSpace ℝ E]
    (e f : ℝ →ᴬ[ℝ] E) (he : Function.Injective e)
    (rP : ({e 0,e 1} : Set E) = {f 0,f 1}) {T : Set E} {a b c d : ℝ}
    (ha : e a ∈ T) (hb : e b ∈ T) (hc : f c ∈ T) (hd : f d ∈ T)
    (hab : Disjoint (e '' Ioo a b) T) (hcd : Disjoint (f '' Ioo c d) T)
    (nZ : ((e '' Ioo a b) ∩ (f '' Ioo c d)).Nonempty) :
    e '' Icc a b = f '' Icc c d := by
  rcases aaTI e f rP with hf | hf
  · have hfun : (f : ℝ → E) = e := funext hf
    rw [hfun] at hc hd hcd nZ ⊢
    exact qXM e he ha hb hc hd hab hcd nZ
  · have hfun : (f : ℝ → E) = fun t => e (1-t) := funext hf
    rw [hfun,aaTK] at hcd nZ
    rw [hfun,aaTJ]
    exact qXM e he ha hb (hf d ▸ hd) (hf c ▸ hc) hab hcd nZ
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem qSd
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (kZ : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim) :
    ∃ k q : Bool → Set V3,
      (∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
        c8 P2 (Sphere \ (k b \ q b)) (q b) ∧
        s.map '' q b = P.map '' (Rim ×ˢ {if b then (1/2 : ℝ) else -(1/2)}) ∧
        (s.map '' k b) ∩ P.wR = s.map '' q b) ∧
      Disjoint (s.map '' k true) (s.map '' k false) ∧
      ((s.map '' k true) ∪ (s.map '' k false)) ∪
        (P.map '' (Rim ×ˢ J)) = S ∧
      ∃ t : ∀ b, oG e ((s.map '' k b) ∪ P.adB b),
        (∀ b, EqOn (t b).map s.map (k b) ∧
          (t b).map '' (Sphere \ (k b \ q b)) = P.adB b) ∧
        Disjoint ((s.map '' k true) ∪ P.adB true)
          ((s.map '' k false) ∪ P.adB false) ∧
        (((s.map '' k true) ∪ P.adB true) ∪
          ((s.map '' k false) ∪ P.adB false)) \ P.wR = S \ P.wR := by
  classical
  have cQ : Disk ×ˢ J ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rintro z ⟨hz,ht⟩
    exact ⟨hz,by constructor <;> linarith [ht.1,ht.2]⟩
  have sW : P.map '' (Rim ×ˢ J) ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (kZ z (cQ ⟨sphere_subset_closedBall hz.1,hz.2⟩)).mpr hz.1
  have kS : P.wR ∩ S = P.map '' (Rim ×ˢ J) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hS⟩
      exact ⟨z,⟨(kZ z (cQ hz)).mp hS,hz.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩,
        sW (mem_image_of_mem _ hz)⟩
  obtain ⟨a,ha,hai,aM5,aaSQ⟩ := P.qXl
  have haS : MapsTo a (m9 8 1) S :=
    fun x hx => sW (aM5.subset (mem_image_of_mem a hx))
  have hone : (1 : V2) ∈ Rim := by simp
  let pole : S := ⟨P.map ((1 : V2),3/4),
    (kZ _ ⟨sphere_subset_closedBall hone,by norm_num⟩).mpr hone⟩
  have bdt : (pole : X) ∉ a '' m9 8 1 := by
    rw [aM5]
    rintro ⟨z,hz,bLH⟩
    have heq := P.injective (cQ ⟨sphere_subset_closedBall hz.1,hz.2⟩)
      ⟨sphere_subset_closedBall hone,by norm_num⟩ bLH
    have hh := congrArg Prod.snd heq
    dsimp at hh
    linarith [hz.2.2]
  obtain ⟨_,k,q,_,_,_,_,_,hk,hdis,hcover,hprod⟩ :=
    s.qXm lV a ha hai haS pole bdt
  have hmark (b : Bool) : s.map '' q b =
      P.map '' (Rim ×ˢ {if b then (1/2 : ℝ) else -(1/2)}) :=
    (hk b).2.2.2.1.trans (aaSQ b)
  have bDT (b : Bool) : s.map '' k b ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    rw [s.map_eq ⟨x,(hk b).2.1 hx⟩]
    exact (s.parametrization ⟨x,(hk b).2.1 hx⟩).property
  have nZ (b : Bool) : (s.map '' k b) ∩ P.wR = s.map '' q b := by
    apply Subset.antisymm
    · intro x hx
      apply (hk b).2.2.2.2.subset
      exact ⟨hx.1,aM5.symm.subset (kS.subset ⟨hx.2,bDT b hx.1⟩)⟩
    · intro x hx
      have hh := (hk b).2.2.2.2.symm.subset hx
      exact ⟨hh.1,(kS.symm.subset (aM5.subset hh.2)).1⟩
  choose t ht fhX using fun b => P.qXn s lV
    (hk b).1 (hk b).2.1 (hprod b).1 kS b (hmark b)
  have coM (b : Bool) : P.adB b ⊆ P.wR := by
    apply image_mono
    rintro z ⟨hz,ht⟩
    refine ⟨hz,?_⟩
    rw [show z.2 = if b then (1/2 : ℝ) else -(1/2) from ht]
    cases b <;> norm_num
  have kgc (b : Bool) : P.adB b ∩ S ⊆ s.map '' q b := by
    rw [hmark b]
    rintro _ ⟨⟨z,hz,rfl⟩,hS⟩
    have aP5 : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨hz.1,?_⟩
      rw [show z.2 = if b then (1/2 : ℝ) else -(1/2) from hz.2]
      cases b <;> norm_num
    exact ⟨z,⟨(kZ z aP5).mp hS,hz.2⟩,rfl⟩
  have dXN : Disjoint (P.adB true) (P.adB false) := by
    apply disjoint_left.mpr
    rintro y ⟨z,hz,hzy⟩ ⟨w,hw,hwy⟩
    have heq := P.injective (cQ (by exact ⟨hz.1,by rw [show z.2 = 1/2 from hz.2]; norm_num⟩))
      (cQ (by exact ⟨hw.1,by rw [show w.2 = -(1/2) from hw.2]; norm_num⟩)) (hzy.trans hwy.symm)
    have hh := congrArg Prod.snd heq
    rw [show z.2 = 1/2 from hz.2,show w.2 = -(1/2) from hw.2] at hh
    norm_num at hh
  refine ⟨k,q,fun b => ⟨(hk b).1,(hk b).2.1,(hprod b).1,hmark b,nZ b⟩,
    hdis,by simpa only [aM5] using hcover,t,fun b => ⟨ht b,fhX b⟩,?_,?_⟩
  · apply disjoint_left.mpr
    rintro x (hr | hc) (hr' | hc')
    · exact disjoint_left.mp hdis hr hr'
    · exact disjoint_left.mp hdis hr (image_mono (hk false).1.1
        (kgc false ⟨hc',bDT true hr⟩))
    · exact disjoint_left.mp hdis (image_mono (hk true).1.1
        (kgc true ⟨hc,bDT false hr'⟩)) hr'
    · exact disjoint_left.mp dXN hc hc'
  · apply Subset.antisymm
    · rintro x ⟨(hr | hc) | (hr | hc),hn⟩
      · exact ⟨bDT true hr,hn⟩
      · exact False.elim (hn (coM true hc))
      · exact ⟨bDT false hr,hn⟩
      · exact False.elim (hn (coM false hc))
    · rintro x ⟨hx,hn⟩
      refine ⟨?_,hn⟩
      rcases hcover.symm.subset hx with (ht | hf) | hb
      · exact Or.inl (Or.inl ht)
      · exact Or.inr (Or.inl hf)
      · exact False.elim (hn ((kS.symm.subset (aM5.subset hb)).1))
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.rqA {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 64)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {fym : Set X0} (a8r : arQ e fym
      (rG phi ⁻¹' {(a : C0)}))
    {j : V2 → X0} (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (kZ : ∀ z : D, j z ∈ frontier
      (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ↔ (z : V2) ∈ Q)
    (rim : C(Q, rG phi ⁻¹' {(a : C0)}))
    (lW : ∀ z : Q, j z = (rim z : X0))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      j3 e (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) ∧
      frontier (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)} ∧
      rG psi ⁻¹' {(b : C0)} = rG phi ⁻¹' {(b : C0)} ∧
      (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) ⊆
        (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ∧
      ∃ aLy : arQ e
        (rG psi ⁻¹' AddCircle.nV (4 * 16) a b)
        (rG psi ⁻¹' {(a : C0)}),
        aLy.complexity < a8r.complexity := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
  have zW (z : V2) (hz : z ∈ Q) : rG phi (j z) = (a : C0) := by
    rw [lW ⟨z, hz⟩]
    exact (rim ⟨z, hz⟩).property
  obtain ⟨P, G, N, j8, hcompact, _, _, _, _, _, _, hGa, hGb, ahi,
    kO, gdf, _, bjJ, dh4⟩ :=
    jw.ab2h hd F ha hab hb he cW
      hj hemb hDR kZ zW
  let f : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda f
  have hq : (rG psi : X0 → C0) = (fun x => (Q0 (G (1, x))).2) := by
    funext x
    change (Q0 (q5 (bda f) x)).2 = _
    rw [bRj]
    rfl
  obtain ⟨aad, H, ⟨auY⟩⟩ := dh4
  have abC : rG psi ⁻¹' AddCircle.nV (4 * 16) a b =
      P.vY := hq ▸ gdf
  have fya : frontier P.vY = rG psi ⁻¹' {(a : C0), (b : C0)} :=
    hq ▸ bjJ
  have i0s := hq ▸ hGa
  have j4 : rG psi ⁻¹' {(b : C0)} =
      rG phi ⁻¹' {(b : C0)} := hq ▸ hGb 1
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have hsplit : frontier R = (rG phi ⁻¹' {(b : C0)}) ∪
      (rG phi ⁻¹' {(a : C0)}) := by
    rw [cW]
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
    exact or_comm
  have m9R : (rG phi ⁻¹' {(b : C0)})ᶜ ∩ frontier R =
      rG phi ⁻¹' {(a : C0)} := by
    rw [hsplit]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact (hx h).elim
      · exact h
    · intro hx
      exact ⟨fun hxb => habq (hx.symm.trans hxb), Or.inr hx⟩
  have aor : rG phi ⁻¹' {(a : C0)} ∪ P.wR ⊆ R := by
    rintro x (hx | hx)
    · exact he.closed.frontier_subset (by rw [hsplit]; exact Or.inr hx)
    · exact P.mDl hx
  have i0t : frontier P.vY = (rG psi ⁻¹' {(b : C0)}) ∪
      (rG psi ⁻¹' {(a : C0)}) := by
    rw [fya]
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
    exact or_comm
  have cDl : Disjoint (rG psi ⁻¹' {(b : C0)})
      (rG psi ⁻¹' {(a : C0)}) := by
    exact Set.disjoint_left.mpr (fun x hxb hxa => habq (hxa.symm.trans hxb))
  have ejK : (rG psi ⁻¹' {(a : C0)}).Nonempty := by
    obtain ⟨x, hx⟩ := d0o psi auY (a : C0)
    exact ⟨x, hx⟩
  have i0u : rG psi ⁻¹' {(a : C0)} ⊆ P.vY := by
    intro x hx
    exact j8.closed.frontier_subset (by rw [i0t]; exact Or.inr hx)
  obtain ⟨aLy⟩ := j8.gXZ hcompact
    (ejK.mono i0u)
    (isClosed_singleton.preimage (rG psi).continuous)
    (isClosed_singleton.preimage (rG psi).continuous)
    cDl i0t ejK
  have aRe := P.kpB m9R kO ahi
    i0s he he.closed.isCompact aor i0u rim (fun z => (lW z).symm)
    anv a8r aLy
  refine ⟨psi, aad, H, ⟨auY⟩, abC ▸ j8, ?_, j4, ?_, ?_⟩
  · rw [abC]
    exact fya
  · rw [abC]
    exact sdiff_subset
  · rw [abC]
    exact ⟨aLy, aRe⟩
theorem aa8.rqB {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 64)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {fym : Set X0} (a8r : arQ e fym
      (rG phi ⁻¹' {(b : C0)}))
    {j : V2 → X0} (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (kZ : ∀ z : D, j z ∈ frontier
      (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ↔ (z : V2) ∈ Q)
    (rim : C(Q, rG phi ⁻¹' {(b : C0)}))
    (lW : ∀ z : Q, j z = (rim z : X0))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      j3 e (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) ∧
      frontier (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)} ∧
      rG psi ⁻¹' {(a : C0)} = rG phi ⁻¹' {(a : C0)} ∧
      (rG psi ⁻¹' AddCircle.nV (4 * 16) a b) ⊆
        (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ∧
      ∃ aLy : arQ e
        (rG psi ⁻¹' AddCircle.nV (4 * 16) a b)
        (rG psi ⁻¹' {(b : C0)}),
        aLy.complexity < a8r.complexity := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
  have zW (z : V2) (hz : z ∈ Q) : rG phi (j z) = (b : C0) := by
    rw [lW ⟨z, hz⟩]
    exact (rim ⟨z, hz⟩).property
  obtain ⟨P, G, N, j8, hcompact, _, _, _, _, _, _, hGa, hGb, ahi,
    kO, gdf, _, bjJ, dh4⟩ :=
    jw.ab2d hd F ha hab hb he cW
      hj hemb hDR kZ zW
  let f : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda f
  have hq : (rG psi : X0 → C0) = (fun x => (Q0 (G (1, x))).2) := by
    funext x
    change (Q0 (q5 (bda f) x)).2 = _
    rw [bRj]
    rfl
  obtain ⟨aad, H, ⟨auY⟩⟩ := dh4
  have abC : rG psi ⁻¹' AddCircle.nV (4 * 16) a b =
      P.vY := hq ▸ gdf
  have fya : frontier P.vY = rG psi ⁻¹' {(a : C0), (b : C0)} :=
    hq ▸ bjJ
  have i0s := hq ▸ hGa
  have j4 : rG psi ⁻¹' {(a : C0)} =
      rG phi ⁻¹' {(a : C0)} := hq ▸ hGb 1
  have habq : (b : C0) ≠ (a : C0) := by
    intro h
    have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h.symm)
  have hsplit : frontier R = (rG phi ⁻¹' {(a : C0)}) ∪
      (rG phi ⁻¹' {(b : C0)}) := by
    rw [cW]
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
  have m9R : (rG phi ⁻¹' {(a : C0)})ᶜ ∩ frontier R =
      rG phi ⁻¹' {(b : C0)} := by
    rw [hsplit]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact (hx h).elim
      · exact h
    · intro hx
      exact ⟨fun hxb => habq (hx.symm.trans hxb), Or.inr hx⟩
  have aor : rG phi ⁻¹' {(b : C0)} ∪ P.wR ⊆ R := by
    rintro x (hx | hx)
    · exact he.closed.frontier_subset (by rw [hsplit]; exact Or.inr hx)
    · exact P.mDl hx
  have i0t : frontier P.vY = (rG psi ⁻¹' {(a : C0)}) ∪
      (rG psi ⁻¹' {(b : C0)}) := by
    rw [fya]
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
  have cDl : Disjoint (rG psi ⁻¹' {(a : C0)})
      (rG psi ⁻¹' {(b : C0)}) := by
    exact Set.disjoint_left.mpr (fun x hxb hxa => habq (hxa.symm.trans hxb))
  have ejK : (rG psi ⁻¹' {(b : C0)}).Nonempty := by
    obtain ⟨x, hx⟩ := d0o psi auY (b : C0)
    exact ⟨x, hx⟩
  have i0u : rG psi ⁻¹' {(b : C0)} ⊆ P.vY := by
    intro x hx
    exact j8.closed.frontier_subset (by rw [i0t]; exact Or.inr hx)
  obtain ⟨aLy⟩ := j8.gXZ hcompact
    (ejK.mono i0u)
    (isClosed_singleton.preimage (rG psi).continuous)
    (isClosed_singleton.preimage (rG psi).continuous)
    cDl i0t ejK
  have aRe := P.kpB m9R kO ahi
    i0s he he.closed.isCompact aor i0u rim (fun z => (lW z).symm)
    anv a8r aLy
  refine ⟨psi, aad, H, ⟨auY⟩, abC ▸ j8, ?_, j4, ?_, ?_⟩
  · rw [abC]
    exact fya
  · rw [abC]
    exact sdiff_subset
  · rw [abC]
    exact ⟨aLy, aRe⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab8E
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qc (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    {j : V2 → X0} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z))
    (hjN : MapsTo j D (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (kZ : ∀ z : D,
      j z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔
        (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ R ∩ wM phi ⁻¹' {(a : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ wM phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ Qc P.vY ∧
      Qc A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (R ∩ wM psi ⁻¹' {(a : C0)}) =
        ((R ∩ wM phi ⁻¹' {(a : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ wM psi ⁻¹' {(b : C0)}) =
        (R ∩ wM phi ⁻¹' {(b : C0)}) ∧
      (R ∩ wM psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ wM phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ wM phi ⁻¹' {(a : C0)}) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let N := R ∩ wM phi ⁻¹' AddCircle.nV p a b
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have e4U (z : D) : wM phi (j z) ≠ (b : C0) := by
    intro hz
    have hzb : j z ∈ R ∩ wM phi ⁻¹' {(b : C0)} := ⟨(hjN z.property).1, hz⟩
    have avH : j z ∈ frontier N := cW.symm.subset (Or.inr (Or.inr hzb))
    have hza := lW z ((kZ z).mp avH)
    exact habq (hza.2.symm.trans hz)
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    ab8A e d hd phi jw ha hab hb
      (R := R) (by
        rw [cW]
        congr 1
        ext x
        simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff]
        tauto)
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hjN hz) (kO ⟨z, hz⟩) (e4U ⟨z, hz⟩)
  have hD : Qc (j '' D) :=
    (isCompact_closedBall (0 : V2) 1).image_of_continuousOn hj.continuousOn
  have a90 : (j '' D).Nonempty := ⟨j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn a90 (hf.abs.mono hDU)
  let rho := (|f y| + (b - a)) / 2
  have jD : 0 < rho := by dsimp [rho]; linarith [abs_nonneg (f y)]
  have dhZ : rho < b - a := by dsimp [rho]; linarith [hbound y (hDU hy)]
  have dh0 : |f y| < rho := by dsimp [rho]; linarith [hbound y (hDU hy)]
  let eta := (p - (b - a)) / 2
  have jh : 0 < eta := by dsimp [eta]; linarith
  have dh1 : eta < p - (b - a) := by dsimp [eta]; linarith
  have bZQ (x : X0) (hx : x ∈ j '' D) : 0 ≤ f x := by
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases aXc : j z ∈ frontier N
    · exact ((hzero _ (hDU ⟨z, hz, rfl⟩)).mp aXc).ge
    · exact ((hpos _ (hDU ⟨z, hz, rfl⟩)).mp
        ((mem_interior_iff_notMem_frontier (hjN hz)).mpr aXc)).le
  let V := U ∩ f ⁻¹' Ioo (-eta) rho
  have hV : IsOpen V := hf.isOpen_inter_preimage hU isOpen_Ioo
  have hDV : j '' D ⊆ V := fun x hx => ⟨hDU hx,
    lt_of_lt_of_le (neg_lt_zero.mpr jh) (bZQ x hx),
    (le_abs_self (f x)).trans_lt ((hmax hx).trans_lt dh0)⟩
  obtain ⟨P, hPV, hopen, j8, hcompact, _, _, _, _, _⟩ :=
    fyf hN he hj hi hjN kZ hV hDV
  have hSV : P.wR ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPV ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfV (i : ι) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' V) :=
    (asx i).mono ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV)
      (fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨psi, A, G, hA, heA, hSA, hAV, hstart, j6, nT, hnormal, aad, hF, hF0,
      fO, hGa, hGb, abC⟩ :=
    ab8D hd jw F0 P hN he hopen hV
      (inter_subset_left.trans hUR) hSV (hf.mono inter_subset_left) hfV
      (fun x hx => zW x hx.1) (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD dhZ dh1 (fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  refine ⟨P, psi, A, G, ?_, j8, hcompact, hA, heA, hSA,
    hAV.trans (inter_subset_left.trans hUR), hstart, j6, nT, hnormal, aad,
    hF, hF0, fO, hGa, hGb, abC, hopen, ?_⟩
  · intro z hz bBl
    exact disjoint_left.mp disjoint_interior_frontier (hUR (hPV hz).1) bBl
  · intro z hz aXc
    refine ⟨interior_subset (hUR (hPV hz).1), ?_⟩
    change wM phi (P.map z) = (a : C0)
    rw [zW _ (hPV hz).1, (hzero _ (hPV hz).1).mp aXc]
    simp
end PoincareMT.aY
end
