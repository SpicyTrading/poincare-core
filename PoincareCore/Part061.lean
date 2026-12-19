/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Homotopy.Lifting
import PoincareCore.Part055
import PoincareCore.Part053
import PoincareCore.Part054
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => MDifferentiableAt
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ContMDiff
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => MDifferentiableWithinAt
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => UniqueDiffWithinAt
local notation:max "Qj" => IsManifold
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => IsCompact
local notation:max "Qn" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
local notation "H% " V => (fun q : F.Point ↦ TotalSpace.mk'
  (Qa ℝ (Fin n)) (E := F.Horizontal) q (V q))
private theorem mn6
    {V : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p) :
    Qb (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n))
      (T% (a84 F V)) p := by
  have hinc : Qe
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : TotalSpace (Qa ℝ (Fin n)) F.Horizontal ↦
        TotalSpace.mk' (ahC n)
          (E := (Qd (gI n) : F.Point → Type _)) v.proj v.2.val) :=
    F.dR9
  exact (hinc.mdifferentiable (by simp) _).comp p hV
private theorem mn7
    {V W : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p) :
    Qb (gI n) 𝓘(ℝ)
      (fun q ↦ F.q8.inner q (V q) (W q)) p := by
  have hg := (F.q8.contMDiff p).mdifferentiableAt (by simp)
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : F.Point ↦ ℝ) hV hW
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2
theorem qlX
    {V W : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p) :
    bqL F (V + W) p =
      bqL F V p + bqL F W p := by
  have hv := mn6 hV
  have hw := mn6 hW
  unfold bqL
  change F.aou p (VectorField.mlieBracket (gI n)
    _ (a84 F V + a84 F W) p) = _
  rw [VectorField.mlieBracket_add_right hv hw, map_add]
theorem qlY
    {V : as6 F} {f : F.Point → ℝ} {p : F.Point}
    (hf : Qb (gI n) 𝓘(ℝ) f p)
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p) :
    bqL F (f • V) p =
      mvfderiv (gI n) f p (F.ajt p) • V p +
        f p • bqL F V p := by
  have hv := mn6 hV
  unfold bqL
  change F.aou p (VectorField.mlieBracket (gI n)
    _ (f • a84 F V) p) = _
  rw [VectorField.mlieBracket_smul_right hf hv, map_add, map_smul, map_smul]
  rw [show F.aou p (a84 F V p) = V p from
    F.bIL p (V p)]
private theorem qlZ (p : F.Point)
    (W : as6 F)
    (hW : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p) :
    TensorialAt (gI n) (Qa ℝ (Fin n))
      (fun V ↦ b6g F V W p) p where
  smul {f V} hf hV := by
    simp only [b6g, Pi.smul_apply', map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul,
      mvfderiv_fun_mul hf (mn7 hV hW),
      qlY hf hV, map_add, ContinuousLinearMap.add_apply]
    ring
  add hV hV' := by
    simp only [b6g, Pi.add_apply, map_add,
      ContinuousLinearMap.add_apply,
      mvfderiv_fun_add (mn7 hV hW)
        (mn7 hV' hW), qlX hV hV']
    ring
private theorem zrG (p : F.Point)
    (V : as6 F)
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p) :
    TensorialAt (gI n) (Qa ℝ (Fin n))
      (fun W ↦ b6g F V W p) p := by
  simpa only [ql0 V] using
    qlZ p V hV
private noncomputable def ql1 (p : F.Point) :
    F.Horizontal p →L[ℝ] F.Horizontal p →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (fun V W ↦ b6g F V W p) p
    (qlZ p) (zrG p)
private theorem ql2 (p : F.Point) (v w : F.Horizontal p) :
    ql1 p v w = byf F p v w :=
  TensorialAt.mkHom₂_apply_eq_extend _ _ v w
theorem ql3
    {V W : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% V) p)
    (hW : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (H% W) p) :
    byf F p (V p) (W p) =
      b6g F V W p := by
  rw [← ql2]
  exact TensorialAt.mkHom₂_apply _ _ hV hW
theorem ql4
    {U : Set F.Point} (hU : IsOpen U) {V W : as6 F}
    (hV : aBV F V U) (hW : aBV F W U)
    {p : F.Point} (hp : p ∈ U) :
    byf F p (V p) (W p) =
      b6g F V W p :=
  ql3
    ((hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hW.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
private theorem mn8
    {V W : as6 F} {p : F.Point}
    (hV : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p)
    (hW : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% W) p) :
    Qh (gI n) 𝓘(ℝ) ∞
      (fun q ↦ F.q8.inner q (V q) (W q)) p := by
  have h := (F.q8.contMDiff p).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : F.Point ↦ ℝ) hV hW
  exact (contMDiffAt_totalSpace.mp h).2
theorem mn4
    {V : as6 F} {p : F.Point}
    (hV : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (H% V) p) :
    Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (H% (bqL F V)) p := by
  have hinc : Qe
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : TotalSpace (Qa ℝ (Fin n)) F.Horizontal ↦
        TotalSpace.mk' (ahC n)
          (E := (Qd (gI n) : F.Point → Type _)) v.proj v.2.val) :=
    F.dR9
  have aaL : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (T% (a84 F V)) p := (hinc _).comp p hV
  have hT : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (T% (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)) :=
    F.b1a
  have : Qj (gI n) (∞ + 1) F.Point := by
    simpa using (inferInstance : IsManifold (gI n) ∞ F.Point)
  have : Qj (gI n) (minSmoothness ℝ 2) F.Point := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have a3X := (hT p).mlieBracket_vectorField aaL (m := ⊤) (by simp)
  have r8 : Qe
      ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) F.Point ↦
        TotalSpace.mk' (Qa ℝ (Fin n))
          (E := F.Horizontal) v.proj (F.aou v.proj v.2)) :=
    F.b5W
  exact (r8 _).comp p a3X
theorem zrH
    {U : Set F.Point} (hU : IsOpen U) {V W : as6 F}
    (hV : aBV F V U) (hW : aBV F W U) :
    Qk (gI n) 𝓘(ℝ) ∞
      (b6g F V W) U := by
  intro p hp
  have hv := hV.contMDiffAt (hU.mem_nhds hp)
  have hw := hW.contMDiffAt (hU.mem_nhds hp)
  have hg := mn8 hv hw
  have hT : Qe (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (T% (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)) :=
    F.b1a
  have hd := (hg.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates (hT p) hg
  have hderiv : Qh (gI n) 𝓘(ℝ) ∞
      (fun q ↦ mvfderiv (gI n)
        (fun r ↦ F.q8.inner r (V r) (W r)) q (F.ajt q)) p := by
    rw [contMDiffAt_totalSpace] at hd
    simp only [id_eq] at hd
    convert hd.2 using 1
    funext q
    simp only [mvfderiv, ContinuousLinearMap.comp_apply]
    simp
    rfl
  exact ((hderiv.sub (mn8 (mn4 hv) hw)).sub
    (mn8 hv (mn4 hw))).contMDiffWithinAt
theorem zrI :
    cC5 F (k := 2)
      (fun p v ↦ byf F p (v 0) (v 1)) := by
  classical
  constructor
  · intro p
    let B := ql1 (F := F) p
    refine ⟨MultilinearMap.mk' (fun v : Fin 2 → F.Horizontal p ↦ B (v 0) (v 1))
      (by
        intro v i x y
        fin_cases i <;> simp [map_add])
      (by
        intro v i a x
        fin_cases i <;> simp [map_smul]), ?_⟩
    intro v
    exact (ql2 p (v 0) (v 1)).symm
  · intro U hU V hV
    apply (zrH hU (hV 0) (hV 1)).congr
    intro p hp
    exact ql4 hU (hV 0) (hV 1) hp
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
namespace aFQ
variable {t : ℝ} (S : aFQ F t)
private theorem zrC (x : S.Point) :
    Qh (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (fun y : S.Point ↦ ContinuousLinearMap.inCoordinates
        (Qa ℝ (Fin n)) (Qd (𝓡 n) : S.Point → Type _)
        (Qa ℝ (Fin n)) F.Horizontal
        x y x.val y.val (S.aoE y).toContinuousLinearMap) x := by
  letI : Qf (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qd (𝓡 n) : S.Point → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hv : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y : S.Point ↦ TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have aaL := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) hx).clm_bundle_apply hv
  have hi : Qe (𝓡 n) (gI n) ∞ (Subtype.val : S.Point → F.Point) :=
    S.aBh
  have hderiv := ((hi x).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    aaL (hi x)
  have r8 : Qe
      ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, E)) ∞
      (fun v : TangentBundle (gI n) F.Point ↦
        TotalSpace.mk' E (E := F.Horizontal) v.proj (F.aou v.proj v.2)) :=
    F.b5W
  have h := (r8 _).comp x hderiv
  rw [contMDiffAt_totalSpace] at h
  apply h.2.congr_of_eventuallyEq
  filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt E F.Horizontal x.val).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E F.Horizontal x.val))] with y hy
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
  congr 2
  apply congrArg (fun w : F.Horizontal y.val ↦ TotalSpace.mk' E y.val w)
  have ht : (S.aoE y ((e.symmL ℝ y) v)).val =
      mfderiv (𝓡 n) (gI n) (Subtype.val : S.Point → F.Point) y
        ((e.symmL ℝ y) v) := S.dQ2 _ _
  change S.aoE y ((e.symmL ℝ y) v) = _
  exact (F.bIL y.val _).symm.trans
    (congrArg (F.aou y.val) ht)
private theorem zrD (x : S.Point) :
    (ContinuousLinearMap.inCoordinates
      (Qa ℝ (Fin n)) (Qd (𝓡 n) : S.Point → Type _)
      (Qa ℝ (Fin n)) F.Horizontal
      x x x.val x.val (S.aoE x).toContinuousLinearMap).IsInvertible := by
  rw [ContinuousLinearMap.inCoordinates_eq
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (ContinuousLinearMap.isInvertible_equiv.comp ContinuousLinearMap.isInvertible_equiv)
private theorem qlV (x : S.Point) :
    Qh (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (fun y : S.Point ↦ ContinuousLinearMap.inCoordinates
        (Qa ℝ (Fin n)) F.Horizontal
        (Qa ℝ (Fin n)) (Qd (𝓡 n) : S.Point → Type _)
        x.val y.val x y (S.aoE y).symm.toContinuousLinearMap) x := by
  letI : Qf (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  have h := (S.zrD x).contDiffAt_map_inverse.contMDiffAt.comp x
    (S.zrC x)
  apply h.congr_of_eventuallyEq
  have hi : Continuous (Subtype.val : S.Point → F.Point) := S.aBh.continuous
  filter_upwards [(trivializationAt (Qa ℝ (Fin n))
      (Qd (𝓡 n) : S.Point → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _),
    hi.continuousAt.preimage_mem_nhds
      ((trivializationAt (Qa ℝ (Fin n)) F.Horizontal x.val).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with y hy hy'
  simp only [Function.comp_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hy hy',
    ContinuousLinearMap.inCoordinates_eq hy' hy]
  simp only [ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_assoc]
theorem zrE
    (V : as6 F) (x : S.Point)
    (hV : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : F.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := F.Horizontal) q (V q)) x.val) :
    Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun y : S.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := (Qd (𝓡 n) : S.Point → Type _)) y
        ((S.aoE y).symm (V y.val))) x := by
  letI : Qf (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  have hi : Qe (𝓡 n) (gI n) ∞ (Subtype.val : S.Point → F.Point) :=
    S.aBh
  exact (S.qlV x).clm_apply_of_inCoordinates
    (b₁ := (Subtype.val : S.Point → F.Point)) (b₂ := id)
    (hV.comp x (hi x)) contMDiffAt_id
theorem fNt
    (V : as6 F) (x : S.Point)
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun q : F.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := F.Horizontal) q (V q)) x.val) :
    Qb (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun y : S.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := (Qd (𝓡 n) : S.Point → Type _)) y
        ((S.aoE y).symm (V y.val))) x := by
  letI : Qf (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  have hi : Qe (𝓡 n) (gI n) ∞ (Subtype.val : S.Point → F.Point) :=
    S.aBh
  have hc := (S.qlV x).mdifferentiableAt (by simp)
  exact hc.clm_apply_of_inCoordinates (b₁ := (Subtype.val : S.Point → F.Point)) (b₂ := id)
    (hV.comp x ((hi x).mdifferentiableAt (by simp))) mdifferentiableAt_id
end aFQ
variable {S : ∀ t : ℝ, aFQ F t}
theorem mn5
    {U : Set F.Point} (hU : IsOpen U) {V : as6 F}
    (hV : aBV F V U) (t : ℝ) :
    Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (bqK S t V)) (Subtype.val ⁻¹' U) := by
  intro x hx
  exact ((S t).zrE V x
    (hV.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
namespace arj
theorem qlW
    (D D' : arj F S) {V : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun q : F.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := F.Horizontal) q (V q)) p) :
    aUw D V p = aUw D' V p := by
  have hv := (S (F.rW p)).fNt V
    (aOx S p) hV
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg ((S (F.rW p)).aoE (aOx S p))
    ((D.at1 (F.rW p)).gmf
      (D'.at1 (F.rW p)) hv
        (((S (F.rW p)).aoE (aOx S p)).symm v))
theorem zrF
    (D D' : arj F S) {V : as6 F} {p : F.Point}
    (hV : Qb (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (fun q : F.Point ↦ TotalSpace.mk' (Qa ℝ (Fin n))
        (E := F.Horizontal) q (V q)) p) :
    aYW D V p = aYW D' V p := by
  unfold aYW
  rw [D.qlW D' hV]
end arj
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem zp2 (A : apE n X) (b c : A.alS)
    (p : aYg (A.box b))
    (hp : (A.box b).tol9 p ∈ (arN (A.box c)).target) :
    let f : aYg (A.box b) → aYg (A.box c) :=
      (arN (A.box c)).symm ∘ (A.box b).tol9
    mfderiv (gI n) (gI n) f p (dGA (A.box b) p) =
      dGA (A.box c) (f p) := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  let f : aYg (A.box b) → aYg (A.box c) :=
    (arN (A.box c)).symm ∘ (A.box b).tol9
  let v := dGA (A.box b) p
  have hf : Qh (gI n) (gI n) ∞ f p :=
    (ezm A b c).contMDiffAt
      (((arN (A.box b)).trans (arN (A.box c)).symm).open_source.mem_nhds
        ⟨mem_univ p, hp⟩)
  obtain ⟨T⟩ := j4E A b c p hp
  have aae := j4F (A.box b) (A.box c) p T
  apply Prod.ext
  · apply ((apO (A.box c).interval).aWs (f p).1).injective
    have heq : (fun q : aYg (A.box b) ↦ (f q).1.val) =ᶠ[𝓝 p]
        (fun q ↦ q.1.val) := aae.mono fun _ h ↦ h.1
    have hnorm : mfderiv (gI n) 𝓘(ℝ)
        ((fun q : aYg (A.box c) ↦ q.1.val) ∘ f) p v = 1 := by
      exact (congrArg (fun L : ahC n →L[ℝ] ℝ ↦ L v)
        (heq.mfderiv_eq (I := gI n) (I' := 𝓘(ℝ)))).trans
          (qln (A.box b) p)
    have hchain := mfderiv_comp_apply p
      ((qlj (A.box c) (f p)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
    rw [mnQ] at hchain
    exact (hchain.symm.trans hnorm).trans
      (((apO (A.box c).interval).aWs (f p).1).apply_symm_apply 1).symm
  · have heq : (fun q : aYg (A.box b) ↦ (f q).2.val) =ᶠ[𝓝 p]
        (fun q ↦ T.a9n q.2.val) := aae.mono fun _ h ↦ h.2
    have hT : Qb (𝓡 n) (𝓡 n) T.a9n p.2.val :=
      (T.smooth.contDiffAt (T.a9n.open_source.mem_nhds T.source_mem)).contMDiffAt
        |>.mdifferentiableAt (by simp)
    have hzero : mfderiv (gI n) (𝓡 n)
        ((fun q : aYg (A.box c) ↦ q.2.val) ∘ f) p v = 0 := by
      apply (congrArg
        (fun L : ahC n →L[ℝ] Qa ℝ (Fin n) ↦ L v)
        (heq.mfderiv_eq (I := gI n) (I' := 𝓡 n))).trans
      change mfderiv (gI n) (𝓡 n)
        (T.a9n ∘ (fun q : aYg (A.box b) ↦ q.2.val)) p v = 0
      rw [mfderiv_comp_apply p hT
        ((eeu (A.box b) p).mdifferentiableAt (by simp)), gNh]
      exact map_zero _
    have hchain := mfderiv_comp_apply p
      ((eeu (A.box c) (f p)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
    rw [gNh] at hchain
    exact hchain.symm.trans hzero
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem zp7
    {E : Type*} [Ql E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (x y : U) (v : E) :
    (trivializationAt E (Qd 𝓘(ℝ, E) : U → Type _) x
      (TotalSpace.mk' E y v)).2 = v := by
  have hy : y ∈ (chartAt E x).source := ⟨trivial, mem_univ y.val⟩
  have hc := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (Qd 𝓘(ℝ, E) : U → Type _) x) hy
    (show TangentSpace 𝓘(ℝ, E) y from v)
  have hd := congrArg (fun L : E →L[ℝ] E ↦ L v)
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hy)
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) y v = v := by
    rw [cIN]
    rfl
  exact hc.symm.trans (hd.trans hv)
theorem zp8
    {E : Type*} [Ql E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) :
    Qe (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p : U × E ↦ TotalSpace.mk' E (E := (Qd 𝓘(ℝ, E) : U → Type _))
        p.1 p.2) := by
  intro p
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_fst, ?_⟩
  have heq : (fun q : U × E ↦
      (trivializationAt E (Qd 𝓘(ℝ, E) : U → Type _) p.1
        (TotalSpace.mk' E q.1 q.2)).2) = Prod.snd := by
    funext q
    exact zp7 U p.1 q.1 q.2
  rw [heq]
  exact contMDiffAt_snd
variable {n : ℕ} {X : Type*} [Qc X]
  {time : X → ℝ} {I : mO}
theorem zp9 (b : byX n X time I) :
    Qe ((gI n).prod (𝓡 n))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun p : aYg b × Qa ℝ (Fin n) ↦
        TotalSpace.mk' (ahC n)
          (E := (Qd (gI n) : aYg b → Type _)) p.1 (0, p.2)) := by
  let := aAo b.interval
  let : Qj (𝓡∂ 1) ∞ b.interval.domain := f2p b.interval
  have ht : Qe ((gI n).prod (𝓡 n))
      ((𝓡∂ 1).prod 𝓘(ℝ, Qa ℝ (Fin 1))) ∞
      (fun p : aYg b × Qa ℝ (Fin n) ↦
        TotalSpace.mk' (Qa ℝ (Fin 1))
          (E := (Qd (𝓡∂ 1) : b.interval.domain → Type _)) p.1.1 0) :=
    (contMDiff_zeroSection ℝ (Qd (𝓡∂ 1) : b.interval.domain → Type _)).comp
      (contMDiff_fst.comp contMDiff_fst)
  have hx : Qe ((gI n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p : aYg b × Qa ℝ (Fin n) ↦
        TotalSpace.mk' (Qa ℝ (Fin n))
          (E := (Qd (𝓡 n) : b.wA → Type _)) p.1.2 p.2) :=
    (zp8 b.wA).comp
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  exact contMDiff_equivTangentBundleProd_symm.comp (ht.prodMk hx)
theorem zqa (A : apE n X) (b : A.alS) :
    letI := aAo (A.box b).interval
    letI := aHZ A
    letI : Qj (gI n) ∞ X := cKK A
    Qe ((gI n).prod (𝓡 n))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun p : aYg (A.box b) × Qa ℝ (Fin n) ↦
        TotalSpace.mk' (ahC n)
          (E := (Qd (gI n) : X → Type _)) ((A.box b).tol9 p.1)
          (mfderiv (gI n) (gI n) (A.box b).tol9 p.1 (0, p.2))) := by
  let := aAo (A.box b).interval
  let : Qj (𝓡∂ 1) ∞ (A.box b).interval.domain := f2p (A.box b).interval
  let := aHZ A
  let : Qj (gI n) ∞ X := cKK A
  exact ((deP A b).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (zp9 (A.box b))
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u v w
open PoincareMT
namespace Poincare.l9.Realization.dGz
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {C : Type v} [Qc C] [Qf (Qa ℝ (Fin n)) C]
  [Qj (𝓡 n) ∞ C] (D : dGz.{u, v, w} F K C)
noncomputable def glued : auf F (apO K) C where
  adn := by
    intro t ht
    obtain ⟨b, hb⟩ := D.covers ⟨t, ht⟩
    exact (D.cylinder b).adn hb
  tol9 := D.map
  embedding := D.zpH
  asE := D.mnN
  bAu := D.qla
  bqJ := D.zpI
  smooth := D.agA
  b09 := D.zpJ
theorem zpK (b : D.index) (t : (apO (D.interval b)).Point) (x : C) :
    D.glued.tol9 (aGP (apO (D.interval b))
      (apO K) (D.subset b) t, x) = (D.cylinder b).tol9 (t, x) :=
  D.map_eq b t x
theorem zpL (b : D.index) (t : (apO (D.interval b)).Point)
    (source : C → F.Point) (h : (D.cylinder b).toa7V.cvJ t source) :
    D.glued.toa7V.cvJ
      (aGP (apO (D.interval b)) (apO K) (D.subset b) t)
      source :=
  fun x ↦ (D.map_eq b t x).trans (h x)
end Poincare.l9.Realization.dGz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem mnZ (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA) :
    eev (L.slice t) (L.bUe b t ht x) =
      cKJ (A.box b) t ht x :=
  Subtype.ext (L.iBN b t ht x)
theorem zq3 (A : apE n X)
    (L : cCK A) (t : ℝ) :
    letI := bhP A t
    Qe (𝓡 n) (𝓡 n) ∞ (eev (L.slice t)) := by
  let := bhP A t
  intro p
  obtain ⟨b, hp⟩ := qlP A L t p
  have hi := (zq2 A L b.val t b.property).contMDiffAt
    ((dGB A L b.val t b.property).open_target.mem_nhds hp)
  have hs := (iGk A b.val t b.property).contMDiff
  apply (hs.contMDiffAt.comp p hi).congr_of_eventuallyEq
  filter_upwards [(dGB A L b.val t b.property).open_target.mem_nhds hp]
    with q hq
  change eev (L.slice t) q =
    cKJ (A.box b.val) t b.property ((dGB A L b.val t b.property).symm q)
  rw [← mnZ]
  congr 1
  rw [← j4O,
    (dGB A L b.val t b.property).right_inv hq]
theorem zq4 (A : apE n X)
    (L : cCK A) (t : ℝ) :
    letI := bhP A t
    Qe (𝓡 n) (𝓡 n) ∞ (eev (L.slice t)).symm := by
  let := bhP A t
  apply (j4D
    (fun b : {b : A.alS // t ∈ (A.box b).interval.domain} ↦
      bMW (A.box b.val) t b.property) (ezo A t)
      (j4N A t) _).mpr
  intro b
  have heq : (eev (L.slice t)).symm ∘
      bMW (A.box b.val) t b.property = L.bUe b.val t b.property :=
    funext (j4O A L b.val t b.property)
  rw [heq]
  exact (L.gKD b.val t b.property).contMDiffOn
noncomputable def cUf (A : apE n X)
    (L : cCK A) (t : ℝ) :
    letI := bhP A t
    Qn (𝓡 n) (𝓡 n) (L.slice t).carrier (bes A.time t) ∞ :=
  letI := bhP A t
  {
    toEquiv := (eev (L.slice t)).toEquiv
    contMDiff_toFun := zq3 A L t
    contMDiff_invFun := zq4 A L t
  }
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Pointwise
universe u
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem qmF (hQ : 0 < Q) (J : Set ℝ) :
    Set.MapsTo (fun s : ℝ ↦ s / Q) (cC6 Q J) J := by
  rintro s ⟨t, ht, rfl⟩
  simpa [mul_div_cancel_left₀, hQ.ne'] using ht
theorem zs8 (hQ : 0 < Q) (J : Set ℝ) (s : ℝ)
    (hJ : Qi ℝ J (s / Q)) :
    Qi ℝ (cC6 Q J) s := by
  have h := hJ.smul (c := Q) hQ.ne'
  change Qi ℝ ((fun t : ℝ ↦ Q * t) '' J) (Q * (s / Q)) at h
  simpa [cC6, mul_div_cancel₀ _ hQ.ne'] using h
theorem zs9
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ)
    (hγ : Qg 𝓘(ℝ) (gI n) γ J (s / Q)) :
    Qg 𝓘(ℝ) (gI n)
      (show ℝ → P.realization.e9.Point from ccx Q γ)
      (cC6 Q J) s := by
  have hc : Qg 𝓘(ℝ) 𝓘(ℝ)
      (fun t : ℝ ↦ t / Q) (cC6 Q J) s :=
    ((hasDerivAt_id s).div_const Q).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hg := hγ.comp s hc (qmF hQ J)
  have hi := P.identification.mdifferentiable (by simp) (γ (s / Q))
  have hp := hi.comp_mdifferentiableWithinAt s hg
  exact hp.congr (fun t _ ↦ (P.b5T (γ (t / Q))).symm)
    (P.b5T (γ (s / Q))).symm
theorem mom
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ)
    (hJ : Qi ℝ J (s / Q))
    (hγ : Qg 𝓘(ℝ) (gI n) γ J (s / Q)) :
    (show ahC n from
      mfderivWithin 𝓘(ℝ) (gI n)
        (show ℝ → P.realization.e9.Point from ccx Q γ)
        (cC6 Q J) s (1 : ℝ)) =
      (1 / Q : ℝ) • (mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q) (1 : ℝ)) := by
  have hc : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t / Q)
      (cC6 Q J) s
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / Q : ℝ)) := by
    simpa using ((hasDerivAt_id s).div_const Q).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hg := hγ.hasMFDerivWithinAt.comp s hc (qmF hQ J)
  have hi := P.identification.mdifferentiable (by simp) (γ (s / Q))
  have hp := hi.hasMFDerivAt.comp_hasMFDerivWithinAt s hg
  have heq := hp.mfderivWithin (zs8 hQ J s hJ).uniqueMDiffWithinAt
  have heq' : (show ℝ →L[ℝ] ahC n from
      mfderivWithin 𝓘(ℝ) (gI n)
        (P.identification ∘ (γ ∘ (fun t : ℝ ↦ t / Q)))
        (cC6 Q J) s) =
      (show ahC n →L[ℝ] ahC n from
        mfderiv (gI n) (gI n) P.identification (γ (s / Q))).comp
      ((show ℝ →L[ℝ] ahC n from
        mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / Q : ℝ))) := heq
  have hfun : (P.identification ∘ (γ ∘ (fun t : ℝ ↦ t / Q))) =
      (show ℝ → P.realization.e9.Point from ccx Q γ) := by
    funext t
    exact P.b5T (γ (t / Q))
  rw [hfun] at heq'
  have hv := congrArg (fun f : ℝ →L[ℝ] ahC n ↦ f 1) heq'
  have heval : (show ahC n from
      mfderivWithin 𝓘(ℝ) (gI n)
        (show ℝ → P.realization.e9.Point from ccx Q γ)
        (cC6 Q J) s (1 : ℝ)) =
      mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q) (1 / Q : ℝ) := by
    exact (hv.trans (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      exact P.qmj _ _))
  rw [heval]
  have hc1 : (show TangentSpace 𝓘(ℝ) (s / Q) from (1 / Q : ℝ)) =
      (1 / Q : ℝ) • (show TangentSpace 𝓘(ℝ) (s / Q) from (1 : ℝ)) := by
    change (1 / Q : ℝ) = (1 / Q) * 1
    rw [mul_one]
  exact (congrArg (fun v : Qd 𝓘(ℝ) (s / Q) ↦
    mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q) v) hc1).trans
    ((mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q)).map_smul _ _)
theorem qmG
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (τ : ℝ)
    (hJ : Qi ℝ J τ)
    (hγ : Qg 𝓘(ℝ) (gI n) γ J τ)
    (ht : HasDerivWithinAt (fun s ↦ R.e9.rW (γ s)) (-1) J τ) :
    (cC7 R.e9 γ J τ).val =
      mfderivWithin 𝓘(ℝ) (gI n) γ J τ (1 : ℝ) +
        R.e9.ajt (γ τ) := by
  have hsmooth : Qe (gI n) 𝓘(ℝ) ∞ R.e9.rW :=
    R.e9.bdJ
  have htime : MDifferentiable (gI n) 𝓘(ℝ) R.e9.rW :=
    hsmooth.mdifferentiable (by simp)
  have hc := mfderiv_comp_mfderivWithin τ (htime (γ τ)) hγ hJ.uniqueMDiffWithinAt
  have hc' : (show ℝ →L[ℝ] ℝ from
      mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (R.e9.rW ∘ γ) J τ) =
      (show ahC n →L[ℝ] ℝ from
        mfderiv (gI n) 𝓘(ℝ) R.e9.rW (γ τ)).comp
      (show ℝ →L[ℝ] ahC n from
        mfderivWithin 𝓘(ℝ) (gI n) γ J τ) := hc
  have ht' : (show ℝ →L[ℝ] ℝ from
      mfderivWithin 𝓘(ℝ) 𝓘(ℝ)
        (fun s ↦ R.e9.rW (γ s)) J τ) =
      ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) :=
    ht.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hJ.uniqueMDiffWithinAt
  let V : Qd (gI n) (γ τ) :=
    mfderivWithin 𝓘(ℝ) (gI n) γ J τ (1 : ℝ)
  let dt : Qd (gI n) (γ τ) →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) R.e9.rW (γ τ)
  have lB : dt V = -1 := by
    exact (congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) (hc'.symm.trans ht')).trans
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (-1 : ℝ))
  have r8 : (cC7 R.e9 γ J τ).val =
      V - dt V • R.e9.ajt (γ τ) :=
    R.e9.cRj _ _
  rw [r8, lB]
  simp [V]
theorem moo
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ)
    (hJ : Qi ℝ J (s / Q))
    (hγ : Qg 𝓘(ℝ) (gI n) γ J (s / Q)) :
    cC7 P.realization.e9 (ccx Q γ)
      (cC6 Q J) s =
      (1 / Q : ℝ) • P.horizontal (γ (s / Q))
        (cC7 R.e9 γ J (s / Q)) := by
  have hd := mom P γ J s hJ hγ
  have hp := congrArg
    (show ahC n → P.realization.e9.Horizontal (γ (s / Q)) from
      P.realization.e9.aou (γ (s / Q))) hd
  change cC7 P.realization.e9 (ccx Q γ)
    (cC6 Q J) s = _ at hp
  rw [hp]
  change P.realization.e9.aou (γ (s / Q))
      ((1 / Q : ℝ) • (show TangentSpace (gI n)
          (show P.realization.e9.Point from γ (s / Q)) from
        mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q) (1 : ℝ))) = _
  rw [map_smul, P.clW]
  rfl
theorem qmH
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ)
    (hJ : Qi ℝ J (s / Q))
    (hγ : Qg 𝓘(ℝ) (gI n) γ J (s / Q)) :
    P.realization.e9.q8.inner (γ (s / Q))
      (cC7 P.realization.e9 (ccx Q γ)
        (cC6 Q J) s)
      (cC7 P.realization.e9 (ccx Q γ)
        (cC6 Q J) s) =
      R.e9.q8.inner (γ (s / Q))
        (cC7 R.e9 γ J (s / Q))
        (cC7 R.e9 γ J (s / Q)) / Q := by
  rw [moo P γ J s hJ hγ]
  simp only [map_smul, smul_apply, smul_eq_mul, P.ahN]
  field_simp [hQ.ne']
theorem zsr
    (P : bJN R Q hQ a) : qmb P where
  differentiable := zs9 P
  derivative := mom P
  zse := qmG
  velocity := moo P
  energy := qmH P
theorem moq (hQ : 0 < Q) :
    cC6 Q (Set.univ : Set ℝ) = Set.univ := by
  ext s
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨s / Q, trivial, mul_div_cancel₀ s hQ.ne'⟩
theorem ccl
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (J : Set ℝ) (T : ℝ)
    (ht : ∀ τ ∈ J, R.e9.rW (γ τ) = T - τ)
    (s : ℝ) (hs : s / Q ∈ J) :
    P.realization.e9.rW (ccx Q γ s) =
      afw Q a T - s := by
  change P.cik.atlas.time (γ (s / Q)) = afw Q a T - s
  rw [P.cik.asE]
  change afw Q a (R.e9.rW (γ (s / Q))) =
    afw Q a T - s
  rw [ht (s / Q) hs]
  unfold afw
  field_simp [hQ.ne']
  ring
theorem zta
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (s : ℝ)
    (hγ : Qb 𝓘(ℝ) (gI n) γ (s / Q)) :
    (show ahC n from
      mfderiv 𝓘(ℝ) (gI n)
        (show ℝ → P.realization.e9.Point from ccx Q γ)
        s (1 : ℝ)) =
      (1 / Q : ℝ) • (mfderiv 𝓘(ℝ) (gI n) γ (s / Q) (1 : ℝ)) := by
  simpa only [moq hQ, mfderivWithin_univ] using
    mom P γ Set.univ s uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt
theorem mob
    (γ : ℝ → R.e9.Point) (τ : ℝ)
    (hγ : Qb 𝓘(ℝ) (gI n) γ τ)
    (ht : HasDerivAt (fun s ↦ R.e9.rW (γ s)) (-1) τ) :
    (cUg R.e9 γ τ).val =
      mfderiv 𝓘(ℝ) (gI n) γ τ (1 : ℝ) + R.e9.ajt (γ τ) := by
  simpa only [cC7, cUg,
    mfderivWithin_univ] using
    qmG γ Set.univ τ uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt ht.hasDerivWithinAt
theorem moc
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (s : ℝ)
    (hγ : Qb 𝓘(ℝ) (gI n) γ (s / Q)) :
    cUg P.realization.e9 (ccx Q γ) s =
      (1 / Q : ℝ) • P.horizontal (γ (s / Q))
        (cUg R.e9 γ (s / Q)) := by
  simpa only [moq hQ, cC7,
    cUg, mfderivWithin_univ] using
    moo P γ Set.univ s uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt
theorem moe
    (P : bJN R Q hQ a)
    (γ : ℝ → R.e9.Point) (s : ℝ)
    (hγ : Qb 𝓘(ℝ) (gI n) γ (s / Q)) :
    P.realization.e9.q8.inner (γ (s / Q))
      (cUg P.realization.e9 (ccx Q γ) s)
      (cUg P.realization.e9 (ccx Q γ) s) =
      R.e9.q8.inner (γ (s / Q))
        (cUg R.e9 γ (s / Q))
        (cUg R.e9 γ (s / Q)) / Q := by
  simpa only [moq hQ, cC7,
    cUg, mfderivWithin_univ] using
    qmH P γ Set.univ s uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem qmu
    (H : dGw.{u, v} R.e9 R.oZ) :
    dGw.{u, v} (aLp R.e9 Q hQ a)
      R.oZ := by
  let P := bI2 R.oZ Q hQ a
  refine {
    jZd := ?_
    mnK := ?_
    iGh := ?_
    fgq := ?_
    iGi := ?_
    fgr := ?_
    iGj := ?_
    d7P := ?_ }
  · intro K L
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro e f s₀ hK hL hef s hsK hsL
    have h₀ : (gNs K e).curve
        ⟨am6 Q a s₀, (a4i Q hQ a K s₀).1 hK⟩ =
      (gNs L f).curve
        ⟨am6 Q a s₀, (a4i Q hQ a L s₀).1 hL⟩ := by
      rw [j4Z, j4Z]
      exact hef
    have h := H.jZd K L (gNs K e)
      (gNs L f) (am6 Q a s₀) _ _ h₀
      (am6 Q a s) ((a4i Q hQ a K s).1 hsK)
      ((a4i Q hQ a L s).1 hsL)
    rw [j4Z, j4Z] at h
    exact h
  · intro C _ K L
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro e f s₀ hK hL source he hf s hsK hsL x
    have he₀ : (eX4 K e).cvJ
        ⟨am6 Q a s₀, (a4i Q hQ a K s₀).1 hK⟩ source := by
      intro y
      exact (iGw K e s₀ hK y).trans (he y)
    have hf₀ : (eX4 L f).cvJ
        ⟨am6 Q a s₀, (a4i Q hQ a L s₀).1 hL⟩ source := by
      intro y
      exact (iGw L f s₀ hL y).trans (hf y)
    have h := H.mnK C K L (eX4 K e)
      (eX4 L f) (am6 Q a s₀) _ _ source he₀ hf₀
      (am6 Q a s) ((a4i Q hQ a K s).1 hsK)
      ((a4i Q hQ a L s).1 hsL) x
    rw [iGw, iGw] at h
    exact h
  · intro C _ K L
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro h e
    let h₀ := eX3 h
    obtain ⟨r, hr⟩ := H.iGh C K L h₀ (eX4 K e)
    refine ⟨mow L r, ?_⟩
    intro s x
    change r.tol9 ((P.diffeomorph L).symm s, x) = _
    rw [hr]
    change e.tol9
      (P.diffeomorph K (aGP _ _ h₀ ((P.diffeomorph L).symm s)), x) = _
    apply congrArg (fun t ↦ e.tol9 (t, x))
    apply Subtype.ext
    exact cgv Q hQ a s.val
  · intro C _ _ _ K L
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    obtain ⟨L, rfl⟩ := drO Q hQ a L
    intro h e
    let h₀ := eX3 h
    obtain ⟨r, hr⟩ := H.fgq C K L h₀ (fqx K e)
    refine ⟨f2t L r, ?_⟩
    intro s x
    change r.tol9 ((P.diffeomorph L).symm s, x) = _
    rw [hr]
    change e.tol9
      (P.diffeomorph K (aGP _ _ h₀ ((P.diffeomorph L).symm s)), x) = _
    apply congrArg (fun t ↦ e.tol9 (t, x))
    apply Subtype.ext
    exact cgv Q hQ a s.val
  · intro C C' _ _ K
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    intro e j hj
    obtain ⟨r, hr⟩ := H.iGi C C' K (eX4 K e) j hj
    refine ⟨mow K r, ?_⟩
    intro s x
    change r.tol9 ((P.diffeomorph K).symm s, x) = _
    rw [hr]
    change e.tol9 (P.diffeomorph K ((P.diffeomorph K).symm s), j x) = _
    rw [Diffeomorph.apply_symm_apply]
  · intro C _ _ _ K
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    intro e U
    obtain ⟨r, hr⟩ := H.fgr C K (fqx K e) U
    refine ⟨f2t K r, ?_⟩
    intro s x
    change r.tol9 ((P.diffeomorph K).symm s, x) = _
    rw [hr]
    change e.tol9 (P.diffeomorph K ((P.diffeomorph K).symm s), x.val) = _
    rw [Diffeomorph.apply_symm_apply]
  · intro C _ _ _ K B J
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    obtain ⟨J, rfl⟩ := ztl Q hQ a J
    intro hsub hopen hcover dGx adq
    let hsub₀ : ∀ b, (J b).domain ⊆ K.domain := fun b ↦ eX3 (hsub b)
    have aEU : ∀ b, IsOpen {t : K.domain | t.val ∈ (J b).domain} :=
      fun b ↦ (j4U Q hQ a K (J b)).1 (hopen b)
    have a5N : ∀ t : K.domain, ∃ b, t.val ∈ (J b).domain :=
      (j4V Q hQ a K B J).1 hcover
    let mox := fun b ↦ fqx (J b) (dGx b)
    have iGx : ∀ (b c : B) (t : ℝ) (hb : t ∈ (J b).domain)
        (hc : t ∈ (J c).domain) (x : C),
        (mox b).tol9 (⟨t, hb⟩, x) = (mox c).tol9 (⟨t, hc⟩, x) := by
      intro b c t hb hc x
      exact adq b c (afw Q a t)
        ((cmD Q hQ a (J b) t).2 hb)
        ((cmD Q hQ a (J c) t).2 hc) x
    obtain ⟨e, he, _⟩ := H.iGj C K B J hsub₀ aEU a5N mox iGx
    let e' := f2t (R := R) (Q := Q) (hQ := hQ) (a := a) K e
    have he' : ∀ (b : B)
        (t : (R.oZ.interval (alD Q hQ a (J b))).Point) (x : C),
        e'.tol9 (aGP _ _ (hsub b) t, x) =
          (dGx b).tol9 (t, x) := by
      intro b t x
      change e.tol9 ((P.diffeomorph K).symm
        (aGP _ _ (hsub b) t), x) = _
      rw [ztm R.oZ Q hQ a K (J b) (hsub₀ b), he]
      exact ztn (J b) (dGx b) t.val t.property x
    refine ⟨e', he', ?_⟩
    intro b t source hb x
    exact (he' b t x).trans (hb x)
  · intro C _ _ _ K
    obtain ⟨K, rfl⟩ := drO Q hQ a K
    intro e
    obtain ⟨G⟩ := H.d7P C K (fqx K e)
    have h := j4X (R := R) (Q := Q) (hQ := hQ) (a := a)
      K (fqx K e) G
    have he : f2t (R := R) (Q := Q) (hQ := hQ) (a := a)
        K (fqx K e) = e := (ccz C K).apply_symm_apply e
    rw [he] at h
    exact ⟨h⟩
end PoincareMT.aNR
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X : Type u} [Qc X] (A B : Set X) (h : B ⊆ A)
def cNf (n : Nat) : a2o A (n + 1) ⟶
    a2o ((Subtype.val : A → X) ⁻¹' B) n :=
  (ekC B A h).δ (n + 1) n rfl
def ac6C :
    cqf A ⟶ eE7 B A h where
  τ₁ := agk ((Subtype.val : A → X) ⁻¹' B)
  τ₂ := agk B
  τ₃ := 𝟙 _
  comm₁₂ := bRv B A
  comm₂₃ := by
    change agk B ≫ aAK h =
      agk A ≫ 𝟙 _
    rw [bnO, Category.comp_id]
theorem nmX (n : Nat) :
    cNf A B h n = cxw A n ≫
      a9o ((Subtype.val : A → X) ⁻¹' B) n := by
  have hn := HomologicalComplex.HomologySequence.δ_naturality
    (ac6C A B h) (bRw A)
    (ekC B A h) (n + 1) n rfl
  change cxw A n ≫
      a9o ((Subtype.val : A → X) ⁻¹' B) n =
    HomologicalComplex.homologyMap (𝟙 (ahz A)) (n + 1) ≫
      cNf A B h n at hn
  rw [HomologicalComplex.homologyMap_id, Category.id_comp] at hn
  exact hn.symm
end PoincareMT.Topology.a41
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qj (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
theorem rWl :
    IsConnected (C.core ∩ C.tZ.carrier) := by
  have he : 0 < C.tZ.epsilon⁻¹ := inv_pos.mpr C.tZ.epsilon_pos
  have hdis x (hc : x ∈ C.core) (j6 : x ∈ C.j9.carrier) : False :=
    Set.disjoint_left.mp C.byD (C.aUF hc) j6
  have c3Z x (hc : x ∈ C.core) (hb : x ∈ C.tZ.lK) : False :=
    Set.disjoint_left.mp C.edj hc (C.ar5.symm ▸ hb)
  rcases C.fZX with ⟨hn, hp⟩ | ⟨hp, hn⟩
  · have hEq : C.core ∩ C.tZ.carrier =
        C.tZ.region (-C.tZ.epsilon⁻¹) 0 := by
      apply Subset.antisymm
      · rintro x ⟨hc, hx⟩
        rcases C.tZ.c01 hx with
          (hneg | aaW) | hpos
        · exact hneg
        · exact (c3Z x hc aaW).elim
        · exact (hdis x hc (hp hpos)).elim
      · intro x hx
        exact ⟨hn hx, hx.1⟩
    rw [hEq]
    exact C.tZ.aXh le_rfl he.le (neg_lt_zero.mpr he)
  · have hEq : C.core ∩ C.tZ.carrier =
        C.tZ.region 0 C.tZ.epsilon⁻¹ := by
      apply Subset.antisymm
      · rintro x ⟨hc, hx⟩
        rcases C.tZ.c01 hx with
          (hneg | aaW) | hpos
        · exact (hdis x hc (hn hneg)).elim
        · exact (c3Z x hc aaW).elim
        · exact hpos
      · intro x hx
        exact ⟨hp hx, hx.1⟩
    rw [hEq]
    exact C.tZ.aXh (neg_nonpos.mpr he.le) le_rfl he
theorem cKi : IsConnected C.core := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  let : LocallyConnectedSpace C.carrier := C.rO.locallyConnectedSpace
  let : ConnectedSpace C.carrier := isConnected_iff_connectedSpace.mp C.aNT
  let A : Set C.carrier := Subtype.val ⁻¹' C.core
  let U : Set C.carrier := Subtype.val ⁻¹' C.tZ.carrier
  have hA : IsOpen A := C.d9s.preimage continuous_subtype_val
  have hU : IsOpen U := C.tZ.rO.preimage continuous_subtype_val
  have a5l : Subtype.val '' (A ∩ U) = C.core ∩ C.tZ.carrier := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, C.aWy hx.1⟩, hx, rfl⟩
  have hAU : IsConnected (A ∩ U) := by
    refine ⟨?_, ?_⟩
    · have hn := C.rWl.nonempty
      rw [← a5l] at hn
      exact hn.of_image
    · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [a5l]
      exact C.rWl.isPreconnected
  have cW : frontier A ⊆ U := by
    intro x hx
    have hb : x.val ∈ C.aa4 := by
      rw [← C.adr5]
      exact continuous_subtype_val.frontier_preimage_subset C.core hx
    exact C.tZ.abQ (C.ar5 ▸ hb)
  have hne : A ≠ univ := by
    intro h
    have j6 := C.j9.abQ C.j9.aay
    let x : C.carrier := ⟨C.j9.center, C.aoh j6⟩
    have hx : x ∈ A := h ▸ mem_univ x
    exact Set.disjoint_left.mp C.byD (C.aUF hx) j6
  have hconn := Poincare.Topology.eSw hA hU hAU cW hne
  have ns8 : Subtype.val '' A = C.core := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, C.aWy hx⟩, hx, rfl⟩
  rw [← ns8]
  exact hconn.image _ continuous_subtype_val.continuousOn
theorem jXF : IsConnected C.vQ := by
  rw [← C.dKV]
  exact C.cKi.closure
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.aaz
variable {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def IsExtension (C D : aaz g ε) : Prop :=
  C.shape.active ⊆ D.shape.active ∧ C.axq ⊆ D.axq ∧
    ∀ i ∈ C.shape.active, C.b9 i = D.b9 i
@[refl] theorem IsExtension.refl (C : aaz g ε) : C.IsExtension C :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ => rfl⟩
@[trans] theorem IsExtension.trans {C D E : aaz g ε}
    (hCD : C.IsExtension D) (hDE : D.IsExtension E) : C.IsExtension E :=
  ⟨hCD.1.trans hDE.1, hCD.2.1.trans hDE.2.1,
    fun i hi => (hCD.2.2 i hi).trans (hDE.2.2 i (hCD.1 hi))⟩
theorem pea {ι : Type*} [Nonempty ι]
    (C : ι → aaz g ε) (hdir : Directed IsExtension C) :
    ∃ L : aaz g ε,
      L.shape.active = ⋃ n, (C n).shape.active ∧
      L.axq = ⋃ n, (C n).axq ∧
      (∀ n, (C n).IsExtension L) ∧
      (⋃ i : {i // i ∈ L.shape.active}, (L.b9 i.1).carrier) =
        ⋃ n, ⋃ i : {i // i ∈ (C n).shape.active}, ((C n).b9 i.1).carrier := by
  classical
  let n₀ : ι := Classical.choice inferInstance
  let J : Set ℤ := ⋃ n, (C n).shape.active
  have hne : J.Nonempty := (C n₀).aBj.mono (subset_iUnion _ n₀)
  have hJ : OrdConnected J := by
    constructor
    intro i hi j hj k hk
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    obtain ⟨m, hm⟩ := mem_iUnion.mp hj
    obtain ⟨p, hnp, hmp⟩ := hdir n m
    exact mem_iUnion.mpr ⟨p, (C p).shape.cIw.out
      (hnp.1 hn) (hmp.1 hm) hk⟩
  obtain ⟨shape, hshape⟩ := ae6.adt4 hne hJ
  have stage (i : ℤ) (hi : i ∈ J) : ∃ n, i ∈ (C n).shape.active := mem_iUnion.mp hi
  let N : ℤ → d9 g := fun i =>
    if hi : i ∈ J then (C (stage i hi).choose).b9 i else (C n₀).b9 i
  have hN (n : ι) (i : ℤ) (hi : i ∈ (C n).shape.active) : N i = (C n).b9 i := by
    have hij : i ∈ J := mem_iUnion.mpr ⟨n, hi⟩
    dsimp only [N]
    rw [dif_pos hij]
    obtain ⟨p, hkp, hnp⟩ := hdir (stage i hij).choose n
    exact (hkp.2.2 i (stage i hij).choose_spec).trans (hnp.2.2 i hi).symm
  have common (i j : ℤ) (hi : i ∈ shape.active) (hj : j ∈ shape.active) :
      ∃ n, i ∈ (C n).shape.active ∧ j ∈ (C n).shape.active := by
    obtain ⟨n, hn⟩ := stage i (hshape ▸ hi)
    obtain ⟨m, hm⟩ := stage j (hshape ▸ hj)
    obtain ⟨p, hnp, hmp⟩ := hdir n m
    exact ⟨p, hnp.1 hn, hmp.1 hm⟩
  let L : aaz g ε := {
    shape := shape
    b9 := N
    axq := ⋃ n, (C n).axq
    selected := by
      intro i hi
      obtain ⟨n, hn⟩ := stage i (hshape ▸ hi)
      obtain ⟨S, hS, aap⟩ := (C n).selected i hn
      exact ⟨S, mem_iUnion.mpr ⟨n, hS⟩, hN n i hn ▸ aap⟩
    aBj := hshape.symm ▸ hne
    aaX := by
      intro i hi
      obtain ⟨n, hn⟩ := stage i (hshape ▸ hi)
      rw [hN n i hn]
      exact (C n).aaX i hn
    boJ := by
      intro i hi j hj hij
      obtain ⟨n, hni, hnj⟩ := common i j hi hj
      rw [hN n i hni, hN n j hnj]
      exact (C n).boJ hni hnj hij
    aX5 := by
      intro i hi hj
      obtain ⟨n, hni, hnj⟩ := common i (i + 1) hi hj
      rw [hN n i hni, hN n (i + 1) hnj]
      exact (C n).aX5 i hni hnj
    aBY := by
      intro i hi hj
      obtain ⟨n, hni, hnj⟩ := common i (i + 1) hi hj
      rw [hN n i hni, hN n (i + 1) hnj]
      exact (C n).aBY i hni hnj
    aGi := by
      intro i hi hj
      obtain ⟨n, hni, hnj⟩ := common i (i + 1) hi hj
      rw [hN n i hni, hN n (i + 1) hnj]
      exact (C n).aGi i hni hnj
    bcp := by
      intro i hi j hj hij
      obtain ⟨n, hni, hnj⟩ := common i j hi hj
      rw [hN n i hni, hN n j hnj]
      exact (C n).bcp i hni j hnj hij
    bkI := by
      intro i hi hj
      obtain ⟨n, hni, hnj⟩ := common i (i + 1) hi hj
      rw [hN n i hni, hN n (i + 1) hnj]
      exact (C n).bkI i hni hnj }
  refine ⟨L, hshape, rfl, ?_, ?_⟩
  · intro n
    refine ⟨?_, subset_iUnion (fun n => (C n).axq) n,
      fun i hi => (hN n i hi).symm⟩
    intro i hi
    change i ∈ shape.active
    rw [hshape]
    exact mem_iUnion.mpr ⟨n, hi⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := stage i.1 (hshape ▸ i.2)
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨i.1, hn⟩, hN n i.1 hn ▸ hi⟩⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hn
      refine mem_iUnion.mpr ⟨⟨i.1, hshape.symm ▸ mem_iUnion.mpr ⟨n, i.2⟩⟩, ?_⟩
      change x ∈ (N i.1).carrier
      rwa [hN n i.1 i.2]
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ata
theorem rPf
    {Q : Type u} [Qc Q]
    [Qf (Qa ℝ (Fin 3)) Q]
    {p : PoincareMT.akp} {U : Set Q}
    (C : PoincareMT.ata Q p U) :
    ∃ e : U ≃ₜ PoincareMT.byA p,
      (∀ x : PoincareMT.M25.abJ.aAL p,
        e (PoincareMT.M25.abJ.ata.a0h
          C x) = ⟨Quotient.mk' x.1, x.2⟩) ∧
      (∀ x : PoincareMT.M25.abJ.aAL p,
        e.symm ⟨Quotient.mk' x.1, x.2⟩ =
          PoincareMT.M25.abJ.ata.a0h
            C x) := by
  have hloc :=
    PoincareMT.M25.abJ.ata.dHj C
  let f : C(PoincareMT.M25.abJ.aAL p, U) :=
    ⟨PoincareMT.M25.abJ.ata.a0h C,
      hloc.continuous⟩
  let q : PoincareMT.M25.abJ.aAL p →
      PoincareMT.byA p :=
    fun x => ⟨Quotient.mk' x.1, x.2⟩
  have r8 : IsOpenQuotientMap
      (@Quotient.mk' PoincareMT.vG PoincareMT.cby) :=
    Poincare.Topology.fj6
      PoincareMT.cby Neg.neg continuous_neg (fun _ _ => Iff.rfl)
  have hq : IsOpenQuotientMap q :=
    r8.qhI
      {y : PoincareMT.akp | y ≠ p}
      (PoincareMT.M25.abJ.i5M p)
  let g : C(PoincareMT.M25.abJ.aAL p,
      PoincareMT.byA p) := ⟨q, hq.continuous⟩
  have hf : Topology.IsQuotientMap f :=
    hloc.isOpenMap.isQuotientMap hloc.continuous
      (PoincareMT.M25.abJ.ata.e6i C)
  have hg : Topology.IsQuotientMap g := hq.isQuotientMap
  have hfg : ∀ x y, f x = f y ↔ g x = g y := by
    intro x y
    have hleft : f x = f y ↔ C.cover x.1 = C.cover y.1 := Subtype.ext_iff
    have hright : g x = g y ↔
        (Quotient.mk' x.1 : PoincareMT.akp) = Quotient.mk' y.1 :=
      Subtype.ext_iff
    exact hleft.trans (((C.fibers x.1 y.1 x.2 y.2).trans
      (@Quotient.eq PoincareMT.vG
        PoincareMT.cby x.1 y.1).symm).trans hright.symm)
  let e := hf.fj7 hg hfg
  have hcomm (x : PoincareMT.M25.abJ.aAL p) :
      e (PoincareMT.M25.abJ.ata.a0h C x) =
        ⟨Quotient.mk' x.1, x.2⟩ :=
    hf.fSQ hg hfg x
  refine ⟨e, hcomm, ?_⟩
  intro x
  rw [← hcomm x]
  exact e.symm_apply_apply _
end PoincareMT.ata
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ.ata
theorem adfr
    {Q : Type u} [Qc Q]
    [Qf (Qa ℝ (Fin 3)) Q]
    {p : akp} {U : Set Q}
    (C : PoincareMT.ata Q p U)
    {K : Set Q} (hK : Qm K) (hKU : K ⊆ U) :
    let L := aAL p ∩ C.cover ⁻¹' K
    Qm L ∧
      interior L = aAL p ∩ C.cover ⁻¹' interior K ∧
      frontier L = aAL p ∩ C.cover ⁻¹' frontier K ∧
      (fun x : vG => -x) '' L = L := by
  classical
  let L : Set vG := aAL p ∩ C.cover ⁻¹' K
  change Qm L ∧
    interior L = aAL p ∩ C.cover ⁻¹' interior K ∧
    frontier L = aAL p ∩ C.cover ⁻¹' frontier K ∧
    (fun x : vG => -x) '' L = L
  let i : aAL p → vG := Subtype.val
  let j : U → Q := Subtype.val
  let f : aAL p → Q := fun x => C.cover x.1
  have nqp : Continuous i := continuous_subtype_val
  have grK : IsOpenMap i :=
    (i5M p).isOpenMap_subtype_val
  have adfD : IsInducing j := IsInducing.subtypeVal
  have adfE : Qm (j ⁻¹' K) := by
    apply adfD.isCompact_preimage' hK
    intro y hy
    exact ⟨⟨y, hKU hy⟩, rfl⟩
  have adfF :
      Qm (a0h C ⁻¹' (j ⁻¹' K)) :=
    (kxc C).isCompact_preimage adfE
  have himage : i '' (a0h C ⁻¹' (j ⁻¹' K)) = L := by
    ext x
    change (∃ y : aAL p, C.cover y.1 ∈ K ∧ y.1 = x) ↔
      x ∈ aAL p ∧ C.cover x ∈ K
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hKx⟩
      exact ⟨⟨x, hx⟩, hKx, rfl⟩
  have hcompact : Qm L := by
    rw [← himage]
    exact adfF.image nqp
  have hclosed : IsClosed L := hcompact.isClosed
  have hlocal : IsLocalHomeomorph f := kxh C
  have aHl : i ⁻¹' L = f ⁻¹' K := by
    ext x
    change (x.1 ∈ aAL p ∧ C.cover x.1 ∈ K) ↔
      C.cover x.1 ∈ K
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  have rSc : i ⁻¹' interior L = f ⁻¹' interior K := by
    rw [grK.preimage_interior_eq_interior_preimage nqp,
      aHl,
      ← hlocal.isOpenMap.preimage_interior_eq_interior_preimage hlocal.continuous]
  have rSd : i ⁻¹' frontier L = f ⁻¹' frontier K := by
    rw [grK.preimage_frontier_eq_frontier_preimage nqp,
      aHl,
      ← hlocal.isOpenMap.preimage_frontier_eq_frontier_preimage hlocal.continuous]
  have hinterior :
      interior L = aAL p ∩ C.cover ⁻¹' interior K := by
    apply Subset.antisymm
    · intro x hx
      have hxL : x ∈ L := interior_subset hx
      have hxD : x ∈ aAL p := hxL.1
      refine ⟨hxD, ?_⟩
      have hx' : (⟨x, hxD⟩ : aAL p) ∈ i ⁻¹' interior L := hx
      rw [rSc] at hx'
      exact hx'
    · rintro x ⟨hxD, hx⟩
      have hx' : (⟨x, hxD⟩ : aAL p) ∈ f ⁻¹' interior K := hx
      rw [← rSc] at hx'
      exact hx'
  have afW :
      frontier L = aAL p ∩ C.cover ⁻¹' frontier K := by
    apply Subset.antisymm
    · intro x hx
      have hxL : x ∈ closure L := frontier_subset_closure hx
      rw [hclosed.closure_eq] at hxL
      have hxD : x ∈ aAL p := hxL.1
      refine ⟨hxD, ?_⟩
      have hx' : (⟨x, hxD⟩ : aAL p) ∈ i ⁻¹' frontier L := hx
      rw [rSd] at hx'
      exact hx'
    · rintro x ⟨hxD, hx⟩
      have hx' : (⟨x, hxD⟩ : aAL p) ∈ f ⁻¹' frontier K := hx
      rw [← rSd] at hx'
      exact hx'
  have hneg : ∀ x ∈ L, (-x : vG) ∈ L := by
    intro x hx
    refine ⟨(dKR p x).mpr hx.1, ?_⟩
    change C.cover (-x) ∈ K
    rw [d07 C hx.1]
    exact hx.2
  have adfG : (fun x : vG => -x) '' L = L := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hneg x hx
    · intro x hx
      refine ⟨-x, hneg x hx, ?_⟩
      simp only [neg_neg]
  exact ⟨hcompact, hinterior, afW, adfG⟩
end PoincareMT.M25.abJ.ata
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
namespace ata
variable {Q : Type u} [Qc Q]
  [Qf (Qa ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
  (C : PoincareMT.ata Q p U)
private theorem adeM
    (L : C(aZ, aAL p)) :
    Continuous (fun q : aZ => (L q).1) :=
  continuous_subtype_val.comp L.continuous
theorem adeN
    (sigma : aZ → Q)
    (hs : Qe (𝓡 2) (𝓡 3) ∞ sigma)
    (hinj : Function.Injective sigma)
    (hU : range sigma ⊆ U)
    (q0 : aZ) (x0 : vG)
    (hx0 : x0 ∈ aAL p)
    (hbase : C.cover x0 = sigma q0) :
    ∃ L : aZ → vG,
      L q0 = x0 ∧
      (∀ q, L q ∈ aAL p) ∧
      (∀ q, C.cover (L q) = sigma q) ∧
      Qe (𝓡 2) (𝓡 3) ∞ L ∧
      IsClosedEmbedding L ∧
      Qe (𝓡 2) (𝓡 3) ∞ (fun q => -L q) ∧
      IsClosedEmbedding (fun q => -L q) ∧
      Disjoint (range L) (range (fun q => -L q)) ∧
      aAL p ∩ C.cover ⁻¹' range sigma =
        range L ∪ range (fun q => -L q) := by
  let : SimplyConnectedSpace aZ :=
    Poincare.Topology.eG2 (n := 2) (by norm_num)
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace
      (Qa ℝ (Fin 2)) aZ
  let adeO : C(aZ, U) :=
    { toFun := fun q => ⟨sigma q, hU (mem_range_self q)⟩
      continuous_toFun := (hs.continuous.comp continuous_id).subtype_mk _ }
  obtain ⟨d08, ⟨hL0, hL⟩, _⟩ :=
    (i6B C).existsUnique_continuousMap_lifts
      adeO q0 ⟨x0, hx0⟩ (by
        apply Subtype.ext
        exact hbase)
  let L : aZ → vG := fun q => (d08 q).1
  have g1d (q : aZ) : L q ∈ aAL p :=
    (d08 q).2
  have adeP : L q0 = x0 := congrArg Subtype.val hL0
  have b7P (q : aZ) :
      C.cover (L q) = sigma q := by
    have hq := congrFun hL q
    exact congrArg Subtype.val hq
  have k1K : Continuous L := adeM d08
  let bge : aZ → vG := fun q => -L q
  have adeQ (q : aZ) : bge q ∈ aAL p :=
    (dKR p (L q)).mpr (g1d q)
  have kxb (q : aZ) : C.cover (bge q) = sigma q := by
    dsimp [bge]
    rw [d07 C (g1d q), b7P]
  have c3W : Function.Injective L := by
    intro q r hqr
    apply hinj
    rw [← b7P q, ← b7P r, hqr]
  have adeR : Function.Injective bge := by
    intro q r hqr
    apply hinj
    rw [← kxb q, ← kxb r, hqr]
  have hdisjoint : Disjoint (range L) (range bge) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨r, hqr⟩
    have hqr' : q = r := by
      apply hinj
      calc
        sigma q = C.cover (L q) := (b7P q).symm
        _ = C.cover (bge r) := congrArg C.cover hqr.symm
        _ = sigma r := kxb r
    subst r
    exact (ne_neg_of_mem_unit_sphere ℝ (L q)) hqr.symm
  have aHl :
      aAL p ∩ C.cover ⁻¹' range sigma =
        range L ∪ range bge := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with ⟨hx, ⟨q, hq⟩⟩
      have adeS : C.cover x = C.cover (L q) :=
        hq.symm.trans (b7P q).symm
      rcases (C.fibers x (L q) hx (g1d q)).mp adeS with h | h
      · exact Or.inl ⟨q, h.symm⟩
      · exact Or.inr ⟨q, h.symm⟩
    · intro x hx
      rcases hx with (⟨q, rfl⟩ | ⟨q, rfl⟩)
      · exact ⟨g1d q, ⟨q, (b7P q).symm⟩⟩
      · exact ⟨adeQ q, ⟨q, (kxb q).symm⟩⟩
  have fhk : Qe (𝓡 2) (𝓡 3) ∞ L := by
    intro q
    let hCq := C.aHq ⟨L q, g1d q⟩
    let inv := hCq.localInverse
    have htarget : L q ∈ inv.target := hCq.localInverse_mem_target
    have hsource : sigma q ∈ inv.source := by
      rw [← b7P q]
      exact hCq.localInverse_mem_source
    have adeT : L ⁻¹' inv.target ∈ 𝓝 q :=
      k1K.continuousAt (inv.open_target.mem_nhds htarget)
    have adeU : sigma ⁻¹' inv.source ∈ 𝓝 q :=
      hs.continuous.continuousAt (inv.open_source.mem_nhds hsource)
    have hev : (fun r => L r) =ᶠ[𝓝 q] (inv ∘ sigma) := by
      filter_upwards [adeT, adeU] with r hrL hrS
      change L r = inv (sigma r)
      have adeV : sigma r = C.cover (L r) := (b7P r).symm
      rw [adeV]
      exact (hCq.localInverse_left_inv hrL).symm
    exact (hCq.localInverse_contMDiffAt.comp_of_eq hs.contMDiffAt
      (b7P q).symm).congr_of_eventuallyEq hev
  have rRS : Qe (𝓡 2) (𝓡 3) ∞ bge := by
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    have hneg : Qe (𝓡 3) (𝓡 3) ∞
        (fun x : vG => -x) := contMDiff_neg_sphere
    exact hneg.comp fhk
  have cok : IsClosedEmbedding L :=
    fhk.continuous.isClosedEmbedding c3W
  have adeW : IsClosedEmbedding bge :=
    rRS.continuous.isClosedEmbedding adeR
  exact ⟨L, adeP, g1d, b7P, fhk, cok,
    rRS, adeW, hdisjoint, aHl⟩
end ata
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M25.abJ
theorem adew
    {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin 3)) M]
    {npS i6o : akp} {U V : Set M}
    (P : PoincareMT.ata M npS U)
    (H : OpenPartialHomeomorph vG vG)
    (hsource : H.source = aAL i6o)
    (htarget : H.target = aAL npS ∩ P.cover ⁻¹' V)
    (hV : V ⊆ U)
    (hH : Qk (𝓡 3) (𝓡 3) ∞ H H.source)
    (hHi : Qk (𝓡 3) (𝓡 3) ∞ H.symm H.target)
    (hodd : ∀ x ∈ H.source, H (-x) = -H x) :
    Nonempty (PoincareMT.ata M i6o V) := by
  have hmap {x : vG} (hx : x ∈ aAL i6o) :
      H x ∈ aAL npS ∧ P.cover (H x) ∈ V := by
    have hh := H.map_source (hsource.symm ▸ hx)
    rw [htarget] at hh
    exact hh
  let dH : PartialDiffeomorph (𝓡 3) (𝓡 3)
      vG vG ∞ :=
    { toPartialEquiv := H.toPartialEquiv
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := hH
      contMDiffOn_invFun := hHi }
  refine ⟨{
    cover := P.cover ∘ H
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmap hx).2
    · intro y hy
      obtain ⟨z, hz, hzy⟩ := P.image_eq.symm.subset (hV hy)
      have hzt : z ∈ H.target := by
        rw [htarget]
        exact ⟨hz, by change P.cover z ∈ V; rw [hzy]; exact hy⟩
      refine ⟨H.symm z, ?_, ?_⟩
      · change H.symm z ∈ aAL i6o
        rw [← hsource]
        exact H.map_target hzt
      · change P.cover (H (H.symm z)) = y
        rw [H.right_inv hzt, hzy]
  · intro x y hx hy
    have hxs : x ∈ H.source := hsource.symm ▸ hx
    have hys : y ∈ H.source := hsource.symm ▸ hy
    have hnys : -y ∈ H.source :=
      hsource.symm ▸ (dKR i6o y).mpr hy
    change P.cover (H x) = P.cover (H y) ↔ x = y ∨ x = -y
    rw [P.fibers (H x) (H y) (hmap hx).1 (hmap hy).1]
    constructor
    · rintro (hxy | hxy)
      · exact Or.inl (H.injOn hxs hys hxy)
      · exact Or.inr (H.injOn hxs hnys (hxy.trans (hodd y hys).symm))
    · rintro (hxy | hxy)
      · exact Or.inl (congrArg H hxy)
      · exact Or.inr ((congrArg H hxy).trans (hodd y hys))
  · intro x
    have hHx : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H x :=
      ⟨dH, hsource.symm ▸ x.property, fun _ _ => rfl⟩
    exact hHx.comp (𝓡 3) M (P.aHq ⟨H x, (hmap x.property).1⟩)
theorem npT
    {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin 3)) M]
    {p : PoincareMT.akp} {V : Set M}
    (P : PoincareMT.ata M p V)
    (U : TopologicalSpace.Opens M)
    (hV : V ⊆ (U : Set M)) (y0 : U) :
    Nonempty (PoincareMT.ata
      U p ((Subtype.val : U → M) ⁻¹' V)) := by
  classical
  let G : vG → U := fun x =>
    if hx : P.cover x ∈ (U : Set M) then ⟨P.cover x, hx⟩ else y0
  have hG {x : vG} (hx : P.cover x ∈ (U : Set M)) :
      (G x).val = P.cover x := by simp only [G, dif_pos hx]
  have hmem {x : vG} (hx : x ∈ aAL p) :
      P.cover x ∈ (U : Set M) :=
    hV (ata.g1c P hx)
  refine ⟨{
    cover := G
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change (G x).val ∈ V
      rw [hG (hmem hx)]
      exact ata.g1c P hx
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := P.image_eq.symm.subset hy
      exact ⟨x, hx, Subtype.ext ((hG (hmem hx)).trans hxy)⟩
  · intro x y hx hy
    rw [Subtype.ext_iff, hG (hmem hx), hG (hmem hy)]
    exact P.fibers x y hx hy
  · intro x
    have hxP := P.aHq x
    have hi := Poincare.auM (𝓡 3) U (G x)
    have hinv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        hi.localInverse (P.cover x) := by
      rw [← hG (hmem x.property)]
      exact hi.localInverse_isLocalDiffeomorphAt
    have hc := hxP.comp (𝓡 3) U hinv
    apply hc.congr_of_eventuallyEq
    have ax7 : P.cover x ∈ hi.localInverse.source := by
      rw [← hG (hmem x.property)]
      exact hi.localInverse_mem_source
    have hev : ∀ᶠ y in 𝓝 (x : vG),
        P.cover y ∈ hi.localInverse.source :=
      hxP.contMDiffAt.continuousAt (hi.localInverse_open_source.mem_nhds ax7)
    have heu : ∀ᶠ y in 𝓝 (x : vG), P.cover y ∈ (U : Set M) :=
      hxP.contMDiffAt.continuousAt (U.isOpen.mem_nhds (hmem x.property))
    filter_upwards [hev, heu] with y hy hyU
    apply Subtype.ext
    rw [hG hyU]
    exact (hi.localInverse_right_inv hy).symm
theorem adey
    {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin 3)) M]
    {N : Type v} [Qc N]
    [Qf (Qa ℝ (Fin 3)) N]
    {p : PoincareMT.akp} {V : Set M}
    (P : PoincareMT.ata M p V)
    (F : Qn (𝓡 3) (𝓡 3) M N ∞) :
    Nonempty (PoincareMT.ata
      N p ((F : M → N) '' V)) := by
  refine ⟨{
    cover := F ∘ P.cover
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · rw [image_comp, P.image_eq]
  · intro x y hx hy
    exact F.injective.eq_iff.trans (P.fibers x y hx hy)
  · intro x
    exact (P.aHq x).comp (𝓡 3) N
      (F.isLocalDiffeomorph (P.cover x))
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
def aul (p : Polygon E (n + 2)) : Set E :=
  ⋃ i : Fin (n + 1), p.edgeSet ℝ i.castSucc
structure aq8 (p : Polygon E (n + 2)) : Prop where
  aTP : Function.Injective p
  bt3 : ∀ i j : Fin (n + 1), i ≠ j →
    p.edgeSet ℝ i.castSucc ∩ p.edgeSet ℝ j.castSucc ⊆
      {p i.castSucc, p i.succ} ∩ {p j.castSucc, p j.succ}
def bde (p : Polygon E (n + 2)) (k : Fin (n + 2)) : Prop :=
  k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
    aBo p k ∩ aul p =
      segment ℝ (p k) (p ((finRotate (n + 2)).symm k)) ∪
        segment ℝ (p k) (p (finRotate (n + 2) k))
end Module
variable {E : Type*} [Ql E] [NormedSpace ℝ E] {n : ℕ}
theorem aCK (p : Polygon E (n + 2)) (i : Fin (n + 1)) :
    p.edgeSet ℝ i.castSucc = segment ℝ (p i.castSucc) (p i.succ) := by
  have hi : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [aRu, hi]
theorem b30 (p : Polygon E (n + 2)) (i : Fin (n + 1)) :
    p.edgeSet ℝ i.castSucc ⊆ aul p :=
  subset_iUnion (fun j : Fin (n + 1) => p.edgeSet ℝ j.castSucc) i
theorem e6B (p : Polygon E (n + 2)) (k : Fin (n + 2)) :
    p k ∈ aul p := by
  by_cases hk : k = Fin.last (n + 1)
  · subst k
    apply b30 p (Fin.last n)
    rw [aCK]
    exact right_mem_segment ℝ _ _
  · have hlt : k.val < n + 1 := by
      have hh : k < Fin.last (n + 1) := Fin.lt_last_iff_ne_last.mpr hk
      exact hh
    let i : Fin (n + 1) := ⟨k.val, hlt⟩
    have hik : i.castSucc = k := Fin.ext rfl
    apply b30 p i
    rw [aCK, hik]
    exact left_mem_segment ℝ _ _
theorem adn0 (p : Polygon E (n + 2)) :
    Qm (aul p) :=
  isCompact_iUnion (fun i : Fin (n + 1) => eYH p i.castSucc)
theorem aq8.kyc {p : Polygon E (n + 2)}
    (hp : aq8 p) (i : Fin (n + 1)) : p i.castSucc ≠ p i.succ := by
  intro h
  have hh := congrArg Fin.val (hp.aTP h)
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega
theorem aq8.eYI {p : Polygon E (n + 2)}
    (hp : aq8 p) (i : Fin (n + 1)) :
    Function.Injective (p.edgePath ℝ i.castSucc) := by
  apply AffineMap.lineMap_injective ℝ
  have hi : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [hi]
  exact hp.kyc i
theorem aq8.aVV {p : Polygon E (n + 2)}
    (hp : aq8 p) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    p k ∈ p.edgeSet ℝ i.castSucc ↔ k = i.castSucc ∨ k = i.succ := by
  constructor
  · intro hk
    have abZ (j : Fin (n + 1)) (hj : p k ∈ p.edgeSet ℝ j.castSucc)
        (hij : i ≠ j) : k = i.castSucc ∨ k = i.succ := by
      have hh := (hp.bt3 i j hij ⟨hk, hj⟩).1
      rcases hh with hh | hh
      · exact Or.inl (hp.aTP hh)
      · exact Or.inr (hp.aTP hh)
    by_cases hlast : k = Fin.last (n + 1)
    · by_cases hi : i = Fin.last n
      · right
        rw [hi, hlast]
        rfl
      · apply abZ (Fin.last n) ?_ hi
        rw [aCK, hlast]
        exact right_mem_segment ℝ _ _
    · have hlt : k.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hlast
      let j : Fin (n + 1) := ⟨k.val, hlt⟩
      have hjk : j.castSucc = k := Fin.ext rfl
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hjk.symm)
      · apply abZ j ?_ hij
        rw [aCK, hjk]
        exact left_mem_segment ℝ _ _
  · rintro (rfl | rfl)
    · rw [aCK]
      exact left_mem_segment ℝ _ _
    · rw [aCK]
      exact right_mem_segment ℝ _ _
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Ql E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable [Ql F] [NormedSpace ℝ F]
theorem rTM
    (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (htime : ∀ p ∈ e.source, (e p).1 = p.1)
    (A : E →L[ℝ] F) (hA : ∀ p ∈ e.source, A (e p).2 = A p.2)
    {S : Set E} (hS : Qm S) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hsource : Icc a b ×ˢ S ⊆ e.source) :
    ∃ Φ : ℝ → Qn 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧
      (∀ x, Φ s x = x) ∧
      (∀ x ∈ S, ∀ t ∈ Ioo a b, Φ t (e (s, x)).2 = (e (t, x)).2) ∧
      (∃ C : Set E, Qm C ∧ C ⊆ Prod.snd '' e.target ∧
        ∀ t x, x ∉ C → Φ t x = x) ∧
      ∀ t x, A (Φ t x) = A x := by
  have hK : Qm (e '' (Icc a b ×ˢ S)) :=
    (isCompact_Icc.prod hS).image_of_continuousOn (e.continuousOn.mono hsource)
  have hKU : e '' (Icc a b ×ˢ S) ⊆ e.target := by
    rintro p ⟨q, hq, rfl⟩
    exact e.map_source (hsource hq)
  let c := fun t (x : S) => (e (t, (x : E))).2
  have dd3 (x : S) (t : ℝ) (ht : t ∈ Ioo a b) :
      (t, c t x) ∈ e '' (Icc a b ×ˢ S) := by
    refine ⟨(t, (x : E)), ⟨Ioo_subset_Icc_self ht, x.2⟩, ?_⟩
    exact Prod.ext (htime _ (hsource ⟨Ioo_subset_Icc_self ht, x.2⟩)) rfl
  have hc (x : S) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun z => c z x) (ggR e (t, c t x)) t :=
    adqx e he htime t x (hsource ⟨Ioo_subset_Icc_self ht, x.2⟩)
  obtain ⟨Φ, hΦ, hzero, bnK, hsupp, aj7⟩ :=
    adrf hK e.open_target hKU (ggR e)
      (adqw e he hi) A (adqy e he A hA)
      c hs dd3 hc
  exact ⟨Φ, hΦ, hzero, fun x hx t ht => bnK ⟨x, hx⟩ t ht, hsupp, aj7⟩
end PoincareMT.M25.abJ
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M]
theorem rW3 {U : Opens M}
    (F : Qn CylModel (𝓡 3) e8 U ∞) :
    (fun p : e8 => (F p : M)) '' {p | 0 < p.2} =
      (U : Set M) \ (fun p : e8 => (F p : M)) '' {p | p.2 ≤ 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 0 < p.2 at hp
    refine ⟨(F p).property, ?_⟩
    rintro ⟨q, hq, heq⟩
    have hqp : q = p := F.injective (Subtype.ext heq)
    subst q
    change p.2 ≤ 0 at hq
    exact not_lt_of_ge hq hp
  · rintro ⟨hxU, hx⟩
    let p := F.symm ⟨x, hxU⟩
    have anH : (F p : M) = x :=
      congrArg (fun y : U => (y : M)) (F.apply_symm_apply ⟨x, hxU⟩)
    refine ⟨p, ?_, anH⟩
    change 0 < p.2
    by_contra hp
    exact hx ⟨p, le_of_not_gt hp, anH⟩
theorem rW4 {U : Opens M}
    (F : Qn CylModel (𝓡 3) e8 U ∞) :
    IsConnected ((fun p : e8 => (F p : M)) '' {p | 0 < p.2}) := by
  have hsource : IsConnected ({p : e8 | 0 < p.2}) := by
    have h := (isConnected_univ (α := aZ)).prod
      (isConnected_Ioi : IsConnected (Ioi (0 : ℝ)))
    convert h using 1
    ext p
    simp
  exact hsource.image _ (continuous_subtype_val.comp F.continuous).continuousOn
variable [Qj (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem advb (N : d9 g) (hN : N.IsSeparating)
    (U V : Opens M) (hNU : N.carrier ⊆ U) (hNV : N.carrier ⊆ V)
    (F : Qn CylModel (𝓡 3) e8 U ∞)
    (B : Qn CylModel (𝓡 3) e8 V ∞)
    (hF : (fun p : e8 => (F p : M)) '' {p | p.2 ≤ 0} =
      {x | x ∈ N.carrier ∧ (N.dD x).2 ≤ 0})
    (hB : (fun p : e8 => (B p : M)) '' {p | p.2 ≤ 0} =
      {x | x ∈ N.carrier ∧ 0 ≤ (N.dD x).2}) :
    let R := (fun p : e8 => (F p : M)) '' {p | 0 < p.2}
    let L := (fun p : e8 => (B p : M)) '' {p | 0 < p.2}
    Disjoint R L ∧ Disjoint R N.lK ∧ Disjoint L N.lK ∧
      (U : Set M) ∪ V = (R ∪ N.lK) ∪ L ∧
      (U : Set M) ∩ V = N.carrier := by
  dsimp only
  let R := (fun p : e8 => (F p : M)) '' {p | 0 < p.2}
  let L := (fun p : e8 => (B p : M)) '' {p | 0 < p.2}
  change Disjoint R L ∧ Disjoint R N.lK ∧ Disjoint L N.lK ∧
    (U : Set M) ∪ V = (R ∪ N.lK) ∪ L ∧ (U : Set M) ∩ V = N.carrier
  have hR : R = (U : Set M) \ {x | x ∈ N.carrier ∧ (N.dD x).2 ≤ 0} := by
    dsimp only [R]
    rw [rW3, hF]
  have hL : L = (V : Set M) \ {x | x ∈ N.carrier ∧ 0 ≤ (N.dD x).2} := by
    dsimp only [L]
    rw [rW3, hB]
  have mo : N.region 0 N.epsilon⁻¹ ⊆ R := by
    intro x hx
    rw [hR]
    exact ⟨hNU hx.1, fun h => not_le_of_gt hx.2.1 h.2⟩
  have abH : N.region (-N.epsilon⁻¹) 0 ⊆ L := by
    intro x hx
    rw [hL]
    exact ⟨hNV hx.1, fun h => not_le_of_gt hx.2.2 h.2⟩
  have rW5 : Disjoint R N.lK := by
    apply disjoint_left.mpr
    intro x hx hxS
    have hs := (N.aDr x).mp hxS
    rw [hR] at hx
    exact hx.2 ⟨hs.1, hs.2.le⟩
  have rW6 : Disjoint L N.lK := by
    apply disjoint_left.mpr
    intro x hx hxS
    have hs := (N.aDr x).mp hxS
    rw [hL] at hx
    exact hx.2 ⟨hs.1, hs.2.ge⟩
  have hdisjoint : Disjoint R L := by
    apply disjoint_left.mpr
    intro x hxR hxL
    have hconn := (rW4 F).isPreconnected.union
      x hxR hxL (rW4 B).isPreconnected
    have hi := inv_pos.mpr N.epsilon_pos
    obtain ⟨p, hp⟩ := (N.aXh (a := 0) (b := N.epsilon⁻¹)
      (by linarith) le_rfl hi).nonempty
    obtain ⟨q, hq⟩ := (N.aXh (a := -N.epsilon⁻¹) (b := 0)
      le_rfl hi.le (by linarith)).nonempty
    have xO : R ∪ L ⊆ connectedComponent N.center := by
      rw [connectedComponent_eq (N.bhJ hp.1)]
      exact hconn.subset_connectedComponent (Or.inl (mo hp))
    apply N.fnR hN hconn xO
      (disjoint_union_left.mpr ⟨rW5, rW6⟩)
    exact ⟨⟨q, Or.inr (abH hq), hq⟩, ⟨p, Or.inl (mo hp), hp⟩⟩
  refine ⟨hdisjoint, rW5, rW6, ?_, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      by_cases hxN : x ∈ N.carrier
      · rcases lt_trichotomy (N.dD x).2 0 with hn | hz | hp
        · exact Or.inr (abH ⟨hxN, (N.aa3 x hxN).2.1, hn⟩)
        · exact Or.inl (Or.inr ((N.aDr x).mpr ⟨hxN, hz⟩))
        · exact Or.inl (Or.inl (mo ⟨hxN, hp, (N.aa3 x hxN).2.2⟩))
      · rcases hx with hx | hx
        · exact Or.inl (Or.inl (by rw [hR]; exact ⟨hx, fun h => hxN h.1⟩))
        · exact Or.inr (by rw [hL]; exact ⟨hx, fun h => hxN h.1⟩)
    · intro x hx
      rcases hx with (hxR | hxS) | hxL
      · exact Or.inl ((hR ▸ hxR).1)
      · exact Or.inl (hNU (N.abQ hxS))
      · exact Or.inr ((hL ▸ hxL).1)
  · apply Subset.antisymm
    · intro x hx
      by_contra hxN
      have hxR : x ∈ R := by rw [hR]; exact ⟨hx.1, fun h => hxN h.1⟩
      have hxL : x ∈ L := by rw [hL]; exact ⟨hx.2, fun h => hxN h.1⟩
      exact disjoint_left.mp hdisjoint hxR hxL
    · exact fun _ hx => ⟨hNU hx, hNV hx⟩
end PoincareMT.aOB
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
end PoincareMT.aaz
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {X Y : Type u} [Qc X] [Qc Y]
def kyC (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) : C(A, B) :=
  ⟨fun x => ⟨f x, hf x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
@[reassoc]
theorem kwg
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) (n : Nat) :
    homologyMap (aqg f hf) (n + 1) ≫ cxw B n =
      cxw A n ≫
        homologyMap (aju.map (TopCat.ofHom (kyC f hf))) n := by
  let F : cqf A ⟶ cqf B :=
    { τ₁ := aju.map (TopCat.ofHom (kyC f hf))
      τ₂ := aju.map (TopCat.ofHom f)
      τ₃ := aqg f hf
      comm₁₂ := by
        dsimp only [cqf, ShortComplex.cokernelSequence,
          ahU]
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl
      comm₂₃ := (bjA f hf).symm }
  exact (HomologySequence.δ_naturality F (bRw A)
    (bRw B) (n + 1) n rfl).symm
theorem adwm [ContractibleSpace X] (A : Set X) (n : Nat) :
    IsIso (cxw A (n + 1)) := by
  change IsIso (g1K A n).hom
  infer_instance
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M15
export PoincareMT.Generalized.asS
  (auP jAV oOM)
end PoincareMT.M15
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private theorem muu {r : Real} (hr : 0 < r) (i : Fin 2 × Fin 2) (j : Fin 2) :
    |contact r i j| = r := by
  rcases i with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [contact, abs_of_pos hr]
private theorem j7x {r : Real} (hr : 0 < r)
    (i : Fin 2 × Fin 2) (j : Fin 2) : contact r i j ≠ 0 := by
  intro heq
  have hh := muu hr i j
  rw [heq, abs_zero] at hh
  linarith
private theorem zLh {r : Real} (hr : 0 < r)
    (i : Fin 2 × Fin 2) {x : E2} (hx : x 0 ^ 2 = x 1 ^ 2)
    (hpos : 0 < x 0 / contact r i 0) (kH : 0 < contact r i 1 * x 1) :
    x = (x 0 / contact r i 0) • contact r i := by
  have h0 : (x 0 / contact r i 0) * contact r i 0 = x 0 :=
    div_mul_cancel₀ _ (j7x hr i 0)
  have hs := (c3N hr i).2
  have hsq : x 1 ^ 2 = ((x 0 / contact r i 0) * contact r i 1) ^ 2 := by
    rw [mul_pow, ← hs, ← mul_pow, h0, hx]
  have h1 : x 1 = (x 0 / contact r i 0) * contact r i 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with adX | hbad
    · exact adX
    · have hstrict := mul_pos hpos (sq_pos_of_ne_zero (j7x hr i 1))
      nlinarith
  ext j
  fin_cases j
  · exact h0.symm
  · exact h1
private theorem zLi {r t : Real} (hr : 0 < r)
    (i : Fin 2 × Fin 2) (ht : 0 < 1 + t) :
    (1 + t) • contact r i ∈ aiU r ↔ t < 0 := by
  change |(1 + t) * contact r i 0| < r ∧
    |(1 + t) * contact r i 1| < r ↔ t < 0
  rw [abs_mul, abs_mul, abs_of_pos ht, muu hr i 0, muu hr i 1]
  constructor
  · intro hx
    nlinarith [hx.1]
  · intro ht0
    constructor <;> nlinarith
theorem qvE
    {h : S2 → Real} (e : OpenPartialHomeomorph E2 S2)
    (he : Qk (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qk (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {r c : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (i : Fin 2 × Fin 2) :
    ∃ δ : Real, 0 < δ ∧ δ < 1 ∧
      ∃ W : Set S2, IsOpen W ∧ e (contact r i) ∈ W ∧
        let γ : Real → S2 := fun t => e ((1 + t) • contact r i)
        Qk 𝓘(Real, Real) (𝓡 2) ∞ γ (Ioo (-δ) δ) ∧
        InjOn γ (Ioo (-δ) δ) ∧
        W ∩ h ⁻¹' {c} = γ '' Ioo (-δ) δ ∧
        (∀ t ∈ Ioo (-δ) δ,
          e.symm (γ t) 0 / contact r i 0 - 1 = t) ∧
        Qk (𝓡 2) 𝓘(Real, Real) ∞
          (fun q => e.symm q 0 / contact r i 0 - 1) W ∧
        (∀ t ∈ Ioo (-δ) δ,
          γ t ∈ connectedComponentIn (h ⁻¹' {c}) (e 0) \ e '' aiU r ↔ 0 ≤ t) := by
  let z := contact r i
  let φ : Real → E2 := fun t => (1 + t) • z
  have hφ : ContDiff Real ∞ φ := (contDiff_const.add contDiff_id).smul contDiff_const
  have hz : z ∈ e.source := hrs (c3N hr i).1.1
  have hzero : (0 : Real) ∈ φ ⁻¹' e.source := by simpa [φ] using hz
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp
    ((e.open_source.preimage hφ.continuous).mem_nhds hzero)
  let δ := min (R / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hφs : MapsTo φ (Ioo (-δ) δ) e.source := by
    intro t ht
    apply hRs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hδR : δ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    constructor <;> linarith [ht.1, ht.2]
  have htpos : ∀ t ∈ Ioo (-δ) δ, 0 < 1 + t := fun t ht => by linarith [ht.1]
  let A : Set E2 := {x | x 0 / z 0 - 1 ∈ Ioo (-δ) δ ∧ 0 < z 1 * x 1}
  have hA : IsOpen A :=
    (isOpen_Ioo.preimage (((EuclideanSpace.proj 0).continuous.div_const (z 0)).sub
      continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj 1).continuous))
  let W := e.target ∩ e.symm ⁻¹' A
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hA
  have muv (t : Real) : φ t 0 / z 0 - 1 = t := by
    change (1 + t) * z 0 / z 0 - 1 = t
    rw [mul_div_cancel_right₀ _ (j7x hr i 0)]
    ring
  have zLj (t : Real) (ht : 0 < 1 + t) : 0 < z 1 * φ t 1 := by
    change 0 < z 1 * ((1 + t) * z 1)
    nlinarith [mul_pos ht (sq_pos_of_ne_zero (j7x hr i 1))]
  have qvF (t : Real) (ht : t ∈ Ioo (-δ) δ) : h (e (φ t)) = c := by
    rw [zF _ (hφs ht)]
    have hs := (c3N hr i).2
    change c - ((1 + t) * z 0) ^ 2 + ((1 + t) * z 1) ^ 2 = c
    change z 0 ^ 2 = z 1 ^ 2 at hs
    rw [mul_pow, mul_pow, hs]
    ring
  have himage : W ∩ h ⁻¹' {c} = (fun t => e (φ t)) '' Ioo (-δ) δ := by
    ext q
    constructor
    · rintro ⟨⟨hqt, hqA⟩, hqc⟩
      let t := e.symm q 0 / z 0 - 1
      have ht : t ∈ Ioo (-δ) δ := hqA.1
      have hs : (e.symm q) 0 ^ 2 = (e.symm q) 1 ^ 2 := by
        have hf := zF (e.symm q) (e.map_target hqt)
        rw [e.right_inv hqt] at hf
        change h q = c at hqc
        linarith
      have hcol := zLh hr i hs
        (show 0 < e.symm q 0 / z 0 by dsimp [t] at ht; linarith [ht.1]) hqA.2
      have heq : φ t = e.symm q := by
        rw [hcol]
        dsimp [φ, t]
        congr 1
        ring
      refine ⟨t, ht, ?_⟩
      change e (φ t) = q
      rw [heq, e.right_inv hqt]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨e.map_source (hφs ht), ?_⟩, qvF t ht⟩
      change e.symm (e (φ t)) ∈ A
      rw [e.left_inv (hφs ht)]
      exact ⟨by rwa [muv], zLj t (htpos t ht)⟩
  have hγ : Qk 𝓘(Real, Real) (𝓡 2) ∞ (fun t => e (φ t)) (Ioo (-δ) δ) :=
    he.comp hφ.contMDiff.contMDiffOn hφs
  have f3Q : e z ∈ connectedComponentIn (h ⁻¹' {c}) (e 0) :=
    muq e hr hrs zF
      ⟨z, ⟨(c3N hr i).1.1, (c3N hr i).2⟩, rfl⟩
  have hγC : (fun t => e (φ t)) '' Ioo (-δ) δ ⊆
      connectedComponentIn (h ⁻¹' {c}) (e 0) := by
    have hconn := isPreconnected_Ioo.image (fun t => e (φ t)) hγ.continuousOn
    have hsub : (fun t => e (φ t)) '' Ioo (-δ) δ ⊆
        connectedComponentIn (h ⁻¹' {c}) (e z) := hconn.subset_connectedComponentIn
      (show e z ∈ (fun t => e (φ t)) '' Ioo (-δ) δ from
        ⟨0, ⟨neg_neg_of_pos hδ, hδ⟩, by simp [φ]⟩)
      (by rintro q ⟨t, ht, rfl⟩; exact qvF t ht)
    rwa [← connectedComponentIn_eq f3Q] at hsub
  refine ⟨δ, hδ, hδ1, W, hW, ?_, hγ, ?_, himage, ?_, ?_, ?_⟩
  · have : e (φ 0) ∈ W := ((himage.symm ▸
      (show e (φ 0) ∈ (fun t => e (φ t)) '' Ioo (-δ) δ from
        ⟨0, ⟨neg_neg_of_pos hδ, hδ⟩, rfl⟩)) : e (φ 0) ∈ W ∩ h ⁻¹' {c}).1
    simpa [φ] using this
  · intro t ht u hu htu
    have heq := e.injOn (hφs ht) (hφs hu) htu
    have hh := congrArg (fun x : E2 => x 0 / z 0 - 1) heq
    simpa only [muv] using hh
  · intro t ht
    rw [e.left_inv (hφs ht)]
    exact muv t
  · exact (((EuclideanSpace.proj 0).contDiff.div_const (z 0)).sub
      contDiff_const).contMDiff.comp_contMDiffOn (hei.mono inter_subset_left)
  · intro t ht
    have hC := hγC ⟨t, ht, rfl⟩
    have himage : e (φ t) ∈ e '' aiU r ↔ φ t ∈ aiU r := by
      constructor
      · rintro ⟨x, hx, heq⟩
        exact e.injOn (hrs (bJP r hx)) (hφs ht) heq ▸ hx
      · exact mem_image_of_mem e
    change e (φ t) ∈ connectedComponentIn (h ⁻¹' {c}) (e 0) ∧
      e (φ t) ∉ e '' aiU r ↔ 0 ≤ t
    rw [and_iff_right hC, himage, zLi hr i (htpos t ht)]
    exact not_lt
end Poincare.Manifold.kG.ahp
end
end
