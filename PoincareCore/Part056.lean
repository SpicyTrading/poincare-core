/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Topology.LocallyConstant.Basic
import PoincareCore.Part050
import PoincareCore.Part049
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => AffineIndependent
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => AffineBasis
local notation:max "Qk" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
theorem qyK
    {h k : S2 → Real}
    (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (hk : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ k)
    (d : Qd E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    (hd : Qf (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qf (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (heq : EqOn h k (d '' closedBall 0 1)) :
    ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = mfderiv (𝓡 2) 𝓘(Real, Real) k x := by
  let P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := hd
      contMDiffOn_invFun := hdi }
  have hball : UniqueDiffOn Real (closedBall (0 : E2) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall (0 : E2) one_ne_zero]; exact ⟨0, mem_ball_self zero_lt_one⟩)
  rintro _ ⟨x, hx, rfl⟩
  have hloc := P.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hds hx)
  have hud : UniqueMDiffWithinAt (𝓡 2) (d '' closedBall (0 : E2) 1) (d x) :=
    (hball x hx).uniqueMDiffWithinAt.image_denseRange
      (hloc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective.denseRange
  rw [← mfderivWithin_eq_mfderiv hud (hh.mdifferentiable (by simp) (d x)),
    ← mfderivWithin_eq_mfderiv hud (hk.mdifferentiable (by simp) (d x))]
  exact mfderivWithin_congr_of_mem heq (mem_image_of_mem d hx)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing.Model
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zOr (p : S2)
    (hx : (p : E3) 0 = 0) (hy : (p : E3) 1 = 0) (hz : (p : E3) 2 = 1) :
    ∃ e : Qd E2 S2, ∃ σ : Fin 2 → Real,
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, Saddle.height (e x) =
        Saddle.height p + ∑ i : Fin 2, σ i * x i ^ 2 := by
  let U := ball (0 : E2) 1
  let R : E2 → Real := fun x => Real.sqrt (1-‖x‖^2)
  let B : E2 → Real := fun x => -(1+R x)⁻¹
  let A : E2 → Real := fun x => B x-1
  let H : E2 → Real := fun x => R x-(x 0)^2
  have hrad (x : E2) (hx : x ∈ U) : 0 < 1-‖x‖^2 := by
    have hh := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hR : ContDiffOn Real ∞ R U :=
    (contDiff_const.sub (contDiff_id.norm_sq Real)).contDiffOn.sqrt
      (fun x hx => (hrad x hx).ne')
  have hB : ContDiffOn Real ∞ B U :=
    ((contDiffOn_const.add hR).inv (fun x _ => by
      have := Real.sqrt_nonneg (1-‖x‖^2)
      dsimp [R]
      linarith)).neg
  have hA : ContDiffOn Real ∞ A U := hB.sub contDiffOn_const
  have zF (x : E2) (hx : x ∈ U) : H x = 1+A x*(x 0)^2+B x*(x 1)^2 := by
    have f3O : (R x)^2 = 1-‖x‖^2 := Real.sq_sqrt (hrad x hx).le
    have hden : 1+R x ≠ 0 := by have := Real.sqrt_nonneg (1-‖x‖^2); dsimp [R]; linarith
    have hd : R x-1 = -‖x‖^2/(1+R x) := by
      apply (eq_div_iff hden).mpr
      nlinarith [f3O]
    rw [Saddle.bBd] at hd
    dsimp [H, A, B]
    field_simp at hd ⊢
    nlinarith [hd]
  obtain ⟨Q, s, t, hs, ht, hQ0, hQz, hQU, hQ, hQi, mvh⟩ :=
    mvi (U := U) isOpen_ball
      (mem_ball_self zero_lt_one) hA hB
      (by norm_num [A, B, R]) (by norm_num [B, R]) zF
  let C := Saddle.cvX.trans (ee9 2).toHomeomorph.toOpenPartialHomeomorph
  have hC0 : C 0 = p := by
    apply Subtype.ext
    ext i
    change (ee9 2 (Saddle.cvX 0) : E3) i = (p : E3) i
    rw [j74, Saddle.quM]
    fin_cases i <;> simp [Saddle.bGI, hx, hy, hz]
  have lzh (x : E2) (hx : x ∈ U) : Saddle.height (C x) = H x := by
    rw [Saddle.bga]
    change (ee9 2 (Saddle.cvX x) : E3) 2 -
      ((ee9 2 (Saddle.cvX x) : E3) 0)^2 = _
    rw [j74, j74,
      Saddle.j7r hx]
    simp [Saddle.dfh, H, R]
  let e := Q.trans C
  let σ : Fin 2 → Real := ![s, t]
  refine ⟨e, σ, ?_, ⟨hQ0, hQU hQ0, mem_univ _⟩,
    by change C (Q 0) = p; rw [hQz, hC0], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hs
    · exact ht
  · exact (ee9 2).contMDiff.comp_contMDiffOn
      (Saddle.mtP.comp (hQ.contMDiffOn.mono inter_subset_left)
        (fun _ hx => hx.2.1))
  · exact hQi.contMDiffOn.comp
      ((Saddle.mtQ.comp (ee9 2).symm.contMDiff).contMDiffOn)
      (fun _ hx => hx.2)
  · intro x hx
    change Saddle.height (C (Q x)) = _
    rw [lzh _ (hQU hx.1), mvh x hx.1, Saddle.bga]
    simp only [σ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
    rw [show (p : E3) 0 = 0 from ‹(p : E3) 0 = 0›]
    ring
theorem zOs (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height p = 0) :
    ∃ e : Qd E2 S2, ∃ σ : Fin 2 → Real,
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, Saddle.height (e x) =
        Saddle.height p + ∑ i : Fin 2, σ i * x i ^ 2 := by
  classical
  obtain ⟨hy, hx | hz⟩ := (Saddle.iIP p).mp hp
  · have hsq : ((p : E3) 2)^2 = 1 := by
      have hn := EuclideanSpace.norm_sq_eq (p : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hx, hy] at hn
      nlinarith
    rcases sq_eq_one_iff.mp hsq with hz | hz
    · exact zOr p hx hy hz
    · have heq : p = Saddle.bGI := by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [Saddle.bGI, hx, hy, hz]
      subst p
      obtain ⟨e, he0, hep, he, hei, zF⟩ := Saddle.quK
      refine ⟨e, ![-1, 1], ?_, he0, hep, he, hei, ?_⟩
      · intro i
        fin_cases i <;> simp
      · intro x hx
        rw [zF x hx, Saddle.dWh]
        simp [Fin.sum_univ_two]
        ring
  · have hn : ((p : E3) 0)^2 = 3/4 := by
      have hh := EuclideanSpace.norm_sq_eq (p : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy, hz] at hh
      nlinarith
    have hx : (p : E3) 0 ≠ 0 := by intro hh; rw [hh] at hn; norm_num at hn
    let positive : Bool := decide (0 < (p : E3) 0)
    let C := dWD positive (-1/2)
    have hroot : Saddle.Nested.a0b (-1/2) = |(p : E3) 0| := by
      unfold Saddle.Nested.a0b
      rw [show (1-(-1/2 : Real)^2) = ((p : E3) 0)^2 by linarith, Real.sqrt_sq_eq_abs]
    have cKq : (if positive then Saddle.Nested.a0b (-1/2)
        else -Saddle.Nested.a0b (-1/2)) = (p : E3) 0 := by
      rw [hroot]
      by_cases hpos : 0 < (p : E3) 0
      · simp [positive, hpos, abs_of_pos hpos]
      · simp [positive, hpos, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hx)]
    have hC0 : C 0 = p := by
      apply Subtype.ext
      rw [qxg positive (by norm_num), cKq]
      ext i
      fin_cases i <;> simp [hy, hz]
    refine ⟨C, fun _ => 1, fun _ => Or.inr rfl, ?_, hC0,
      qxh _ _, qxi _ _, ?_⟩
    · rw [mvj]
      norm_num [Saddle.Nested.bhL]
    · intro x hxC
      have hxc := mvj positive (-1/2) ▸ hxC
      rw [zOt positive hxc, Saddle.bga, hz, hn]
      simp only [Fin.sum_univ_two, one_mul]
      ring
end Poincare.Manifold.kG.Saddle.af4.Closing.Model
end
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem acLg (A : E →ᵃ[ℝ] ℝ)
    {a b : E} (hab : A a ≠ A b) (c : ℝ) :
    (segment ℝ a b ∩ {x | A x = c}).Subsingleton := by
  rintro x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨u, _, rfl⟩ := hx
  obtain ⟨v, _, rfl⟩ := hy
  have huv : lineMap (A a) (A b) u = lineMap (A a) (A b) v := by
    simpa only [A.apply_lineMap] using hxc.trans hyc.symm
  exact congrArg (lineMap a b) (lineMap_injective ℝ hab huv)
end AffineMap
namespace Geometry.SimplicialComplex
section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def ge3 (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (c : ℝ) : Set E :=
  {x | ∃ s ∈ K.faces, s.card ≤ 2 ∧
    x ∈ convexHull ℝ (s : Set E) ∧ A x = c}
theorem acLh (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {s : Finset E} (hs : s ∈ K.faces) (hsc : s.card ≤ 2) (c : ℝ) :
    (convexHull ℝ (s : Set E) ∩ {x | A x = c}).Subsingleton := by
  classical
  have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with af9 | u6
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp af9
    simp only [Finset.coe_singleton, convexHull_singleton]
    intro x hx y hy
    exact Set.subsingleton_singleton hx.1 hy.1
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp u6
    have ha : a ∈ K.vertices := K.down_closed hs
      (by simp) (Finset.singleton_nonempty a)
    have hb : b ∈ K.vertices := K.down_closed hs
      (by simp) (Finset.singleton_nonempty b)
    have ju : A a ≠ A b := fun h => hab (hA ha hb h)
    simpa only [Finset.coe_pair, convexHull_pair] using
      A.acLg ju c
theorem acLi (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ)
    (hA : InjOn A K.vertices) (c : ℝ) :
    (K.ge3 A c).Finite := by
  have cQ : {s : Finset E | s ∈ K.faces ∧ s.card ≤ 2}.Finite :=
    hK.subset fun _ hs => hs.1
  have hunion := cQ.biUnion (fun s hs =>
    (K.acLh A hA hs.1 hs.2 c).finite)
  apply hunion.subset
  rintro x ⟨s, hs, hsc, hxs, hxc⟩
  exact mem_iUnion₂.mpr ⟨s, ⟨hs, hsc⟩, hxs, hxc⟩
end Algebraic
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acLj
    (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {c : ℝ} {x : E}
    (hx : x ∈ K.space ∩ {x | A x = c})
    (hmark : x ∉ K.ge3 A c) :
    ∃ t ∈ K.faces, t.card = 3 ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
  obtain ⟨t, ht, htc, hst⟩ := hpure s hs
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
  refine ⟨t, ht, htc, ?_⟩
  by_contra hnot
  have cW : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hxt, hnot⟩
  obtain ⟨v, hvt, hxv⟩ :=
    (AffineIndependent.bYE
      (K.nonempty_of_mem_faces ht) (K.indep ht) x).mp cW
  have hcard : (t.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvt, htc]
  have n8 : t.erase v ∈ K.faces := K.down_closed ht
    (Finset.erase_subset v t) (Finset.card_pos.mp (by omega))
  exact hmark ⟨t.erase v, n8, hcard.le, hxv, hx.2⟩
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable (E : Type*) [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abD6 :
    ∃ K : SimplicialComplex ℝ E, K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)) := by
  let e : Qa ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨J, _, a1w, hJ⟩ :=
    rGg (N := Module.finrank ℝ E) 1 (by norm_num)
  have hf : J.n9 e :=
    J.wY e.toContinuousLinearMap.toContinuousAffineMap
  let p := e.toHomeomorph.toOpenPartialHomeomorph
  have hsource : J.space ⊆ p.source := subset_univ _
  have hind (s : Finset (Qa ℝ (Fin (Module.finrank ℝ E))))
      (hs : s ∈ J.faces) : Qh ℝ ((↑) : ↥(p '' (s : Set _)) → E) :=
    hf.gWD e.injective.injOn hs
  have aJQ (s : Finset (Qa ℝ (Fin (Module.finrank ℝ E))))
      (hs : s ∈ J.faces) :
      p '' convexHull ℝ (s : Set _) = convexHull ℝ (p '' (s : Set _)) := hf.image_convexHull hs
  let D := J.eEW p (p.injOn.mono hsource) hind aJQ
  have cMK : D.space = univ := by
    change (J.eEW p (p.injOn.mono hsource) hind aJQ).space = univ
    rw [kt8, a1w]
    rw [image_univ]
    exact e.surjective.range_eq
  refine ⟨D, cMK, fun y => ?_⟩
  exact J.ni1 p hsource hind aJQ (fun x _ => hJ x)
    y (cMK.symm ▸ mem_univ y)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace AbstractSimplicialComplex
variable {ι E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F] {A : AbstractSimplicialComplex ι}
noncomputable def aKx.complex (v : A.aKx E) :
    SimplicialComplex ℝ E := v.property.2.choose
theorem aKx.gZ6 (v : A.aKx E) :
    v.complex.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v.val '' (s : Set ι)} :=
  v.property.2.choose_spec.1
theorem aKx.ekn (v : A.aKx E) :
    ∀ s ∈ v.complex.faces, LinearIndependent ℝ ((↑) : s → E) :=
  v.property.2.choose_spec.2.1
theorem aKx.fy6 (v : A.aKx E) :
    InjOn (NormedSpace.normalize : E → E) v.complex.space :=
  v.property.2.choose_spec.2.2
theorem aKx.gZ7 [Qg E] (v : A.aKx E) :
    v.complex.faces = (fun s : Finset ι => s.image v.val) '' A.faces := by
  rw [v.gZ6]
  ext t
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans he.symm)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.coe_image⟩
theorem aKx.rGN (v : A.aKx E) :
    v.complex.vertices = range v.val := by
  classical
  ext y
  change {y} ∈ v.complex.faces ↔ _
  rw [v.gZ7]
  constructor
  · rintro ⟨s, _, he⟩
    dsimp only at he
    have hy : y ∈ s.image v.val := by rw [he]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, A.singleton_mem i, by simp⟩
theorem aKx.acOR [Finite ι] (v : A.aKx E) :
    v.complex.faces.Finite := by
  classical
  let := Fintype.ofFinite ι
  rw [v.gZ7]
  exact (Set.toFinite A.faces).image _
noncomputable def aKx.cone (v : A.aKx E) : SimplicialComplex ℝ E := by
  classical
  exact v.complex.aNl v.ekn v.fy6
theorem aKx.acOS [Finite ι]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (v : A.aKx E) (w : A.aKx F)
    (Q : E →L[ℝ] F) (hQ : ∀ i, Q (v.val i) = w.val i) :
    ∃ (g : F → E) (e : v.cone.space ≃ₜ w.cone.space),
      w.cone.n9 g ∧ (∀ x : v.cone.space, (e x : F) = Q x) ∧
      (∀ y : w.cone.space, (e.symm y : E) = g y) := by
  classical
  apply v.complex.acOT w.complex v.acOR
    v.ekn v.fy6
    w.ekn w.fy6 Q
  · intro x hx y hy he
    rw [v.rGN] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [hQ, hQ] at he
    exact congrArg v.val (w.property.1 he)
  · rw [v.gZ7, w.gZ7, Set.image_image]
    congr 1
    funext s
    rw [Finset.image_image]
    congr 1
    exact funext hQ |>.symm
theorem aKx.acOU [Finite ι]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (v : A.aKx E) (w : A.aKx F)
    (Q : E →L[ℝ] F) (hQ : ∀ i, Q (v.val i) = w.val i) : InjOn Q v.cone.space := by
  obtain ⟨_, e, _, he, _⟩ := v.acOS w Q hQ
  intro x hx y hy hxy
  have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
    Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))
  exact congrArg Subtype.val (e.injective hexy)
noncomputable def dva (A : AbstractSimplicialComplex ι)
    (b : Module.Basis ι ℝ E) : A.aKx E :=
  ⟨b, A.m7u b.linearIndependent⟩
theorem e4G.acLX [Finite ι]
    [FiniteDimensional ℝ F] {b : Module.Basis ι ℝ E}
    (Q : A.e4G b F) : InjOn Q.val (A.dva b).cone.space := by
  let := b.finiteDimensional_of_finite
  exact (A.dva b).acOU
    ⟨fun i => Q.val (b i), Q.property⟩ Q.val (fun _ => rfl)
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qg E]
theorem kfn
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hG : (K.lJ.pZ.induce
      {v : K.vertices | 0 < A (v : E)}).Preconnected) :
    IsPreconnected (K.space ∩ {x | 0 < A x}) := by
  classical
  let V := {v : K.vertices // 0 < A (v : E)}
  let G := K.lJ.pZ.induce {v : K.vertices | 0 < A (v : E)}
  have hconv : Convex ℝ {x | 0 < A x} := (convex_Ioi (0 : ℝ)).affine_preimage A
  have u6 (u v : V) (h : G.Adj u v) :
      JoinedIn (K.space ∩ {x | 0 < A x}) (u.val : E) (v.val : E) := by
    have he : ({(u.val : E), (v.val : E)} : Finset E) ∈ K.faces := by
      have n8 := h.2
      change ({u.val, v.val} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at n8
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using n8
    apply JoinedIn.of_segment_subset
    intro x hx
    refine ⟨?_, hconv.segment_subset u.property v.property hx⟩
    apply K.convexHull_subset_space he
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using hx
  have coW (u v : V) (p : G.Walk u v) :
      JoinedIn (K.space ∩ {x | 0 < A x}) (u.val : E) (v.val : E) := by
    induction p with
    | @nil u => exact JoinedIn.refl ⟨K.vertices_subset_space u.val.property, u.property⟩
    | @cons u v w h p ih => exact (u6 u v h).trans ih
  have axB (x : E) (hx : x ∈ K.space ∩ {x | 0 < A x}) :
      ∃ v : V, JoinedIn (K.space ∩ {x | 0 < A x}) (v.val : E) x := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
    have hpos : ∃ v ∈ s, 0 < A v := by
      by_contra h
      push Not at h
      have hbound : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
        convexHull_min (fun y hy => h y hy) ((convex_Iic (0 : ℝ)).affine_preimage A)
      exact (show 0 < A x from hx.2).not_ge (hbound hxs)
    obtain ⟨v, hv, hvA⟩ := hpos
    have hvK : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    refine ⟨⟨⟨v, hvK⟩, hvA⟩, JoinedIn.of_segment_subset ?_⟩
    intro y hy
    exact ⟨K.convexHull_subset_space hs ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hv) hxs hy), hconv.segment_subset hvA hx.2 hy⟩
  by_cases hne : (K.space ∩ {x | 0 < A x}).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hux⟩ := axB x hx
    have abf : IsPathConnected (K.space ∩ {x | 0 < A x}) := by
      refine ⟨x, hx, ?_⟩
      intro y hy
      obtain ⟨v, hvy⟩ := axB y hy
      obtain ⟨p⟩ := hG u v
      exact hux.symm.trans ((coW u v p).trans hvy)
    exact abf.isConnected.isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty
theorem abO0
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (hn : (K.lJ.pZ.induce
      {v : K.vertices | A (v : E) < c}).Preconnected)
    (hp : (K.lJ.pZ.induce
      {v : K.vertices | c < A (v : E)}).Preconnected) :
    IsPreconnected (K.space ∩ {x | A x < c}) ∧
      IsPreconnected (K.space ∩ {x | c < A x}) := by
  have g0l : {v : K.vertices | 0 < (AffineMap.const ℝ E c - A) (v : E)} =
      {v : K.vertices | A (v : E) < c} := by
    ext v
    change (0 < c - A (v : E)) ↔ A (v : E) < c
    exact sub_pos
  have g0m : {v : K.vertices | 0 < (A - AffineMap.const ℝ E c) (v : E)} =
      {v : K.vertices | c < A (v : E)} := by
    ext v
    change (0 < A (v : E) - c) ↔ c < A (v : E)
    exact sub_pos
  have hneg := K.kfn
    (AffineMap.const ℝ E c - A) (g0l.symm ▸ hn)
  have hpos := K.kfn
    (A - AffineMap.const ℝ E c) (g0m.symm ▸ hp)
  change IsPreconnected (K.space ∩ {x | 0 < c - A x}) at hneg
  change IsPreconnected (K.space ∩ {x | 0 < A x - c}) at hpos
  exact ⟨by simpa only [sub_pos] using hneg, by simpa only [sub_pos] using hpos⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qg E]
theorem acRQ
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {x : E} (hx : x ∈ K.space) (hxv : x ∉ K.vertices) :
    x ∈ closure (K.space ∩ {y | A y < A x}) ∧
      x ∈ closure (K.space ∩ {y | A x < A y}) := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have am4 : (s : Set E) ⊆ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image A (K.nonempty_of_mem_faces hs)
  obtain ⟨q, hq, hmax⟩ := s.exists_max_image A (K.nonempty_of_mem_faces hs)
  have hlo : A p ≤ A x := convexHull_min (fun v hv => hmin v hv)
    ((convex_Ici (A p)).affine_preimage A) hxs
  have hhi : A x ≤ A q := convexHull_min (fun v hv => hmax v hv)
    ((convex_Iic (A q)).affine_preimage A) hxs
  have ku2 : A p < A x := by
    apply lt_of_le_of_ne hlo
    intro heq
    have hxp := s.rJM A (hA.mono am4)
      hp hmin hxs heq.symm
    exact hxv (hxp.symm ▸ am4 hp)
  have f6H : A x < A q := by
    apply lt_of_le_of_ne hhi
    intro heq
    have bW3 : InjOn (-A) (s : Set E) := fun _ hv _ hw h =>
      hA (am4 hv) (am4 hw) (neg_injective h)
    have hxq := s.rJM (-A) bW3 hq
      (fun v hv => neg_le_neg (hmax v hv)) hxs (congrArg Neg.neg heq)
    exact hxv (hxq.symm ▸ am4 hq)
  have n8 := K.convexHull_subset_space hs
  have abH := (convex_convexHull ℝ (s : Set E)).egv A
    hxs (subset_convexHull ℝ _ hp) ku2
  have mo := (convex_convexHull ℝ (s : Set E)).eB0 A
    hxs (subset_convexHull ℝ _ hq) f6H
  exact ⟨closure_mono (inter_subset_inter_left _ n8) abH,
    closure_mono (inter_subset_inter_left _ n8) mo⟩
theorem rJN
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (p q : K.vertices) (hpq : K.lJ.pZ.Adj p q)
    (ju : A q < A p) :
    (p : E) ∈ closure (K.space ∩ {y | A y < A p}) := by
  have n8 : ({(p : E), (q : E)} : Finset E) ∈ K.faces := by
    have h := hpq.2
    change ({p, q} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using h
  have hp : (p : E) ∈ convexHull ℝ (↑({(p : E), (q : E)} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  have hq : (q : E) ∈ convexHull ℝ (↑({(p : E), (q : E)} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact closure_mono (inter_subset_inter_left _ (K.convexHull_subset_space n8))
    ((convex_convexHull ℝ _).egv A hp hq ju)
theorem rlU
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    (bdH : ∀ c,
      (K.lJ.pZ.induce {v : K.vertices | A (v : E) < c}).Preconnected ∧
        (K.lJ.pZ.induce {v : K.vertices | c < A (v : E)}).Preconnected)
    {x p q : E} (hx : x ∈ K.space) (hp : p ∈ K.vertices) (hq : q ∈ K.vertices)
    (hpx : A p < A x) (hxq : A x < A q) :
    x ∈ closure (K.space ∩ {y | A y < A x}) ∧
      x ∈ closure (K.space ∩ {y | A x < A y}) := by
  by_cases hxv : x ∈ K.vertices
  · let : Finite K.vertices := (K.asy hK).to_subtype
    have hAv : Function.Injective (fun v : K.vertices => A v) :=
      fun v w h => Subtype.ext (hA v.property w.property h)
    obtain ⟨v, hxv', hv⟩ := K.lJ.pZ.rJO
      (fun v : K.vertices => A v) hAv (fun c => (bdH c).1)
      (p := ⟨x, hxv⟩) (q := ⟨p, hp⟩) hpx
    have acRR : ∀ c,
        (K.lJ.pZ.induce {v : K.vertices | -A (v : E) < c}).Preconnected := by
      intro c
      have hs : {v : K.vertices | -A (v : E) < c} =
          {v : K.vertices | -c < A (v : E)} := by
        ext v
        change (-A (v : E) < c) ↔ -c < A (v : E)
        exact neg_lt
      exact hs.symm ▸ (bdH (-c)).2
    obtain ⟨w, hxw, hw⟩ := K.lJ.pZ.rJO
      (fun v : K.vertices => -A v) (fun v w h => hAv (neg_injective h)) acRR
      (p := ⟨x, hxv⟩) (q := ⟨q, hq⟩) (neg_lt_neg hxq)
    refine ⟨K.rJN A ⟨x, hxv⟩ v hxv' hv, ?_⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using
      K.rJN (-A) ⟨x, hxv⟩ w hxw hw
  · exact K.acRQ A hA hx hxv
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
theorem acMa {X ι κ : Type*} [Finite ι] [Finite κ]
    (D : ι → Set X) (F : κ → Set X) (e : ι ≃ κ) (he : ∀ i, D i = F (e i)) :
    aJW D = aJW F := by
  classical
  have hdisj : Pairwise (fun i j => Disjoint (D i) (D j)) ↔
      Pairwise (fun i j => Disjoint (F i) (F j)) := by
    constructor
    · intro h i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [← he i, ← he j]
      exact h (fun h => hij (congrArg e h))
    · intro h i j hij
      rw [he i, he j]
      exact h (fun h => hij (e.injective h))
  simp only [aJW, hdisj, Nat.card_congr e]
end Set
namespace Polygon
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
theorem rLr (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (e : K.bVp A) {t : Finset E}
    (ht : t ∈ K.faces) (htc : t.card = 3) (het : e.val ⊆ t) :
    ∃! v : K.eE5 A,
      e.val ∪ K.c6j A v = t := by
  classical
  have he := K.e5Y hA e ht htc het
  by_cases hz : ∃ q ∈ t, A t q = 0
  · obtain ⟨q, hqt, ajO⟩ := hz
    have hqK : q ∈ K.vertices := K.down_closed ht
      (Finset.singleton_subset_iff.mpr hqt) (Finset.singleton_nonempty q)
    let q' : K.cpT A := ⟨q, hqK, t, ht, htc, hqt, ajO⟩
    have hqe : q ∉ e.val := fun h => he.ne_zero h ajO
    have b9E : e.val ⊆ t.erase q := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hqe (h ▸ hx), het hx⟩
    have heq : e.val = t.erase q := Finset.eq_of_subset_of_card_le b9E (by
      rw [Finset.card_erase_of_mem hqt, htc, K.i4N A e])
    refine ⟨.inl q', ?_, ?_⟩
    · change e.val ∪ {q} = t
      rw [Finset.union_singleton, heq, Finset.insert_erase hqt]
    · intro v hv
      cases v with
      | inl r =>
        have hqr : q ∈ e.val ∪ {r.val} := hv.symm ▸ hqt
        have i1b : q = r.val := by
          exact Finset.mem_singleton.mp ((Finset.mem_union.mp hqr).resolve_left hqe)
        exact congrArg Sum.inl (Subtype.ext i1b.symm)
      | inr f =>
        have hft : f.val ⊆ t := hv ▸ Finset.subset_union_right
        have hf := K.e5Y hA f ht htc hft
        have i4O : q ∈ e.val ∪ f.val := hv.symm ▸ hqt
        exact False.elim (hf.ne_zero ((Finset.mem_union.mp i4O).resolve_left hqe) ajO)
  · have hreg : ∀ v ∈ t, A t v ≠ 0 := fun v hv hzero => hz ⟨v, hv, hzero⟩
    have gfy := ((A t).dtw e.val
      (fun v hv => hreg v (het hv))).mp he
    obtain ⟨f, hf, i4P⟩ := gfy.i4L htc het
    have hfA := ((A t).dtw f
      (fun v hv => hreg v (hf.2.1 hv))).mpr hf.1
    have hfK : f ∈ K.faces := K.down_closed ht hf.2.1
      (Finset.card_pos.mp (by rw [hf.1.card]; decide))
    let f' : K.bVp A := ⟨f, hfK, t, ht, htc, hf.2.1, hfA⟩
    refine ⟨.inr f', ?_, ?_⟩
    · exact Finset.gfe gfy.card hf.1.card htc het hf.2.1 hf.2.2.symm
    · intro v hv
      cases v with
      | inl q =>
        have hqt : q.val ∈ t := hv ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
        exact False.elim (hreg q.val hqt (K.g0s hA q ht htc hqt))
      | inr g =>
        have hgt : g.val ⊆ t := hv ▸ Finset.subset_union_right
        have hge : g.val ≠ e.val := by
          intro h
          have hsize : (e.val ∪ g.val).card = 3 := hv ▸ htc
          rw [h, Finset.union_self, gfy.card] at hsize
          omega
        have hg := K.e5Y hA g ht htc hgt
        have nlB := ((A t).dtw g.val
          (fun w hw => hreg w (hgt hw))).mp hg
        exact congrArg Sum.inr (Subtype.ext (i4P g.val ⟨nlB, hgt, hge⟩))
end Geometry.SimplicialComplex
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
theorem kvC (A : E →ᵃ[ℝ] ℝ) (u v : E) :
    A.aJR ({u, v} : Finset E) ↔
      (A u < 0 ∧ 0 < A v) ∨ (A v < 0 ∧ 0 < A u) := by
  constructor
  · rintro ⟨x, y, hx, hy, hpair⟩
    have hxm : x ∈ ({u, v} : Finset E) := by
      change x ∈ (↑({u, v} : Finset E) : Set E)
      rw [hpair]
      simp
    have hym : y ∈ ({u, v} : Finset E) := by
      change y ∈ (↑({u, v} : Finset E) : Set E)
      rw [hpair]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
    rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
    · exact False.elim (hx.not_gt hy)
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact False.elim (hx.not_gt hy)
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, v, hu, hv, Finset.coe_pair⟩
    · exact ⟨v, u, hv, hu, by rw [Finset.coe_pair, Set.pair_comm]⟩
end AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qg E]
theorem rLs (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    {q a u v : E}
    (htu : ({q, a, u} : Finset E) ∈ K.faces) (gbG : ({q, a, u} : Finset E).card = 3)
    (htv : ({q, a, v} : Finset E) ∈ K.faces) (gbH : ({q, a, v} : Finset E).card = 3)
    (ha : A {q, a, u} a ≠ 0) (haa : A {q, a, u} a = A {q, a, v} a)
    (hu : A {q, a, u} u < 0) (hv : 0 < A {q, a, v} v) :
    ∃! e : K.bVp A, e.val = {a, u} ∨ e.val = {a, v} := by
  have hesu : ({a, u} : Finset E) ⊆ {q, a, u} := Finset.subset_insert _ _
  have nlC : ({a, v} : Finset E) ⊆ {q, a, v} := Finset.subset_insert _ _
  have heKu : ({a, u} : Finset E) ∈ K.faces := K.down_closed htu hesu (by simp)
  have heKv : ({a, v} : Finset E) ∈ K.faces := K.down_closed htv nlC (by simp)
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hav : A {q, a, v} a < 0 := haa ▸ ha
    have hev : (A {q, a, v}).aJR ({a, v} : Finset E) :=
      ((A {q, a, v}).kvC a v).mpr (Or.inl ⟨hav, hv⟩)
    let e : K.bVp A := ⟨{a, v}, heKv, {q, a, v}, htv, gbH, nlC, hev⟩
    refine ⟨e, Or.inr rfl, ?_⟩
    intro f hf
    rcases hf with hf | hf
    · have hft : f.val ⊆ {q, a, u} := hf ▸ hesu
      have ekx := K.e5Y hA f htu gbG hft
      rw [hf, (A {q, a, u}).kvC] at ekx
      rcases ekx with ekx | ekx <;> linarith
    · exact Subtype.ext hf
  · have hav : 0 < A {q, a, v} a := haa ▸ ha
    have heu : (A {q, a, u}).aJR ({a, u} : Finset E) :=
      ((A {q, a, u}).kvC a u).mpr (Or.inr ⟨hu, ha⟩)
    let e : K.bVp A := ⟨{a, u}, heKu, {q, a, u}, htu, gbG, hesu, heu⟩
    refine ⟨e, Or.inl rfl, ?_⟩
    intro f hf
    rcases hf with hf | hf
    · exact Subtype.ext hf
    · have hft : f.val ⊆ {q, a, v} := hf ▸ nlC
      have ekx := K.e5Y hA f htv gbH hft
      rw [hf, (A {q, a, v}).kvC] at ekx
      rcases ekx with ekx | ekx <;> linarith
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rLu (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    convexHull ℝ (t : Set E) ∩ K.c5M A =
      convexHull ℝ (t : Set E) ∩ {x | A t x = 0} := by
  ext x
  constructor
  · rintro ⟨hxt, s, hs, hsc, hxs, hz⟩
    exact ⟨hxt, (hA s hs hsc t ht htc x hxs hxt).mp hz⟩
  · rintro ⟨hxt, hz⟩
    exact ⟨hxt, t, ht, htc, hxt, hz⟩
theorem abBF (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) {F : Type*} (f : E → F) (N : Set F)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (h : ∀ t ∈ K.faces, t.card = 3 → ∀ x ∈ convexHull ℝ (t : Set E),
      A t x = 0 ↔ f x ∈ N) :
    K.c5M A = K.space ∩ f ⁻¹' N := by
  ext x
  constructor
  · rintro ⟨t, ht, htc, hxt, hz⟩
    exact ⟨K.convexHull_subset_space ht hxt, (h t ht htc x hxt).mp hz⟩
  · rintro ⟨hx, hfx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt := convexHull_mono hst hxs
    exact ⟨t, ht, htc, hxt, (h t ht htc x hxt).mpr hfx⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem cvZ : IsConnected (P.boundary ℝ) := by
  obtain ⟨e⟩ := P.blL hP hinj
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr inferInstance)
theorem rKP {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    frontier (connectedComponentIn (P.boundary ℝ)ᶜ q) = P.boundary ℝ :=
  (P.rKk hP hinj).rH5
    P.isClosed_boundary (P.cvZ hP hinj) hq
theorem acU8 :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  obtain ⟨a, ha, b, hb, aqt⟩ :=
    (P.rKk hP hinj).acNy
      P.isClosed_boundary (P.cvZ hP hinj)
  refine ⟨a, ha, b, hb, Subset.antisymm ?_ ?_⟩
  · intro q hq
    rcases aqt q hq with heq | heq
    · exact Or.inl (heq ▸ mem_connectedComponentIn hq)
    · exact Or.inr (heq ▸ mem_connectedComponentIn hq)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
end Polygon
end
section
open Set
namespace Polygon
variable {E ι : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acOf (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    {s₀ s₁ b d Z : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (j8 : s₀ ∩ s₁ = b) (q : E) (hqb : q ∈ b) (hbd : b ⊆ d)
    (adi : (s₀ ∪ s₁) ∩ Z = b ∪ ⋃ i, (P i).boundary ℝ)
    (hdP : ∀ i, d ∩ (P i).boundary ℝ ⊆ {q}) :
    ∃ I : Set ι,
      (∀ i ∈ I, (P i).boundary ℝ ⊆ s₀ ∧ (P i).boundary ℝ ∩ s₁ ⊆ {q}) ∧
      (∀ i ∉ I, (P i).boundary ℝ ⊆ s₁ ∧ (P i).boundary ℝ ∩ s₀ ⊆ {q}) ∧
      ((((s₀ ∪ d) ∩ Z) \ d) ∪ (d ∩ {q})) =
        (⋃ i : I, (P i).boundary ℝ) ∪ {q} ∧
      ((((s₁ ∪ d) ∩ Z) \ d) ∪ (d ∩ {q})) =
        (⋃ i : (Iᶜ : Set ι), (P i).boundary ℝ) ∪ {q} ∧
      Nat.card I + Nat.card (Iᶜ : Set ι) = Nat.card ι := by
  classical
  have hpre (i : ι) : IsPreconnected ((P i).boundary ℝ \ {q}) := by
    obtain ⟨e⟩ := (P i).blL (hPe i) (hPi i)
    exact (dZ1 ((P i).boundary ℝ) e q).isPreconnected
  have hcover (i : ι) : (P i).boundary ℝ ⊆ s₀ ∪ s₁ := fun x hx =>
    (adi.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))).1
  have hinter (i : ι) : (P i).boundary ℝ ∩ (s₀ ∩ s₁) ⊆ {q} :=
    fun x hx => hdP i ⟨hbd (j8.subset hx.2), hx.1⟩
  obtain ⟨I, h₀, h₁, he₀, he₁⟩ := acRx hs₀ hs₁ q
    (j8.symm.subset hqb) (fun i => (P i).boundary ℝ) hpre hcover hinter
  have hdR : d ∩ (⋃ i, (P i).boundary ℝ) ⊆ {q} := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.2
    exact hdP i ⟨hx.1, hxi⟩
  refine ⟨I, h₀, h₁, ?_, ?_, ?_⟩
  · exact (rIj adi hbd q (hbd hqb) hdR).trans he₀
  · have i4f : (s₁ ∪ s₀) ∩ Z = b ∪ ⋃ i, (P i).boundary ℝ := by
      rw [union_comm s₁ s₀]
      exact adi
    exact (rIj i4f hbd q (hbd hqb) hdR).trans he₁
  · rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl I)
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem aYl (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {x : E} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  let T := hfinite.toFinset.filter (fun s : Finset E => x ∈ convexHull ℝ (s : Set E))
  have hT : T.Nonempty := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨s, Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hxs⟩⟩
  obtain ⟨s, hsT, hmin⟩ := T.exists_min_image (fun t => t.card) hT
  obtain ⟨gRP, hxs⟩ := Finset.mem_filter.mp hsT
  have hsK := hfinite.mem_toFinset.mp gRP
  refine ⟨s, hsK, ?_⟩
  by_contra hnot
  have cW : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hxs, hnot⟩
  obtain ⟨i, hi, hxi⟩ := ((K.indep hsK).bYE
    (K.nonempty_of_mem_faces hsK) x).mp cW
  have hne : (s.erase i).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hxi
  have heK := K.down_closed hsK (Finset.erase_subset i s) hne
  have heT : s.erase i ∈ T :=
    Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr heK, hxi⟩
  have hc := hmin (s.erase i) heT
  have hlt := Finset.card_erase_lt_of_mem hi
  omega
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qg E]
theorem gWL (K : SimplicialComplex ℝ E)
    {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card = 3) {p : E} (hp : p ∈ t) :
    t.erase p ∈ K.faces ∧ (t.erase p).card = 2 ∧ t.erase p ⊆ t := by
  have hc : (t.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hcard]
  exact ⟨K.down_closed ht (Finset.erase_subset p t)
    (Finset.card_pos.mp (by omega)), hc, Finset.erase_subset p t⟩
omit [Qg E] in
theorem gbE [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card = 3) :
    t.centroid ℝ id ∈ interior (convexHull ℝ (t : Set E)) := by
  let b := (K.indep ht).bY5 (by omega : t.card = Module.finrank ℝ E + 1)
  have hc := b.centroid_mem_interior_convexHull
  change Finset.univ.centroid ℝ ((↑) : t → E) ∈ interior (convexHull ℝ (range b)) at hc
  simpa only [Finset.centroid_univ, b, AffineIndependent.iZh] using hc
theorem kmU [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card = 3) :
    frontier (convexHull ℝ (t : Set E)) =
      ⋃ p : t, convexHull ℝ ((t.erase p : Finset E) : Set E) := by
  let b := (K.indep ht).bY5 (by omega : t.card = Module.finrank ℝ E + 1)
  have hi : intrinsicInterior ℝ (convexHull ℝ (t : Set E)) =
      interior (convexHull ℝ (t : Set E)) := by
    apply Subset.antisymm _ interior_subset_intrinsicInterior
    intro x hx
    have hb := b.eBW (by simpa [b] using hx)
    simpa [b] using hb
  have cW : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
      frontier (convexHull ℝ (t : Set E)) := by
    rw [← closure_sdiff_intrinsicInterior, hi, frontier]
  rw [← cW]
  ext x
  rw [AffineIndependent.bYE
    (K.nonempty_of_mem_faces ht) (K.indep ht) x]
  simp only [mem_iUnion, Subtype.exists, exists_prop]
theorem m2G (K : SimplicialComplex ℝ E)
    {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htcard : t.card = 3) (hucard : u.card = 3) (hne : t ≠ u) :
    convexHull ℝ (t : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      frontier (convexHull ℝ (t : Set E)) ∩ frontier (convexHull ℝ (u : Set E)) := by
  have htu : t ∩ u ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, by
    intro h
    have hsub : t ⊆ u := h ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))⟩
  have hut : t ∩ u ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, by
    intro h
    have hsub : u ⊆ t := h ▸ Finset.inter_subset_left
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
  intro x hx
  have hxi : x ∈ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull ht hu hx
  exact ⟨intrinsicFrontier_subset_frontier ((K.indep ht).bGV htu hxi),
    intrinsicFrontier_subset_frontier ((K.indep hu).bGV hut hxi)⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace AffineIndependent
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem e0Y
    {s : Finset E} (hs : Qh ℝ ((↑) : s → E))
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = p := by
  classical
  obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hp)
  refine ⟨w, ?_, hsum, hval⟩
  intro v hv
  by_contra hpos
  have hzero : w v = 0 := le_antisymm (not_lt.mp hpos) (hw v hv)
  have acXB : p ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
    apply Finset.mem_convexHull'.mpr
    refine ⟨w, fun x hx => hw x (Finset.mem_of_mem_erase hx), ?_, ?_⟩
    · exact (s.sum_erase hzero).trans hsum
    · exact (s.sum_erase (f := fun x => w x • x)
        (show w v • v = 0 by rw [hzero, zero_smul])).trans hval
  have cW := hs.bGV (Finset.erase_ssubset hv) acXB
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at cW
  exact cW.2 hp
end AffineIndependent
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acXC (K : SimplicialComplex ℝ E)
    (s : K.faces) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s.val : Set E))) :
    ∃ c : K.faces → E,
      (∀ t : K.faces, ∃ w : E → ℝ, (∀ v ∈ t.val, 0 < w v) ∧
        (∑ v ∈ t.val, w v) = 1 ∧ (∑ v ∈ t.val, w v • v) = c t) ∧ c s = p := by
  classical
  let c : K.faces → E := fun t => if t = s then p else t.val.centroid ℝ id
  refine ⟨c, ?_, by simp [c]⟩
  intro t
  by_cases hts : t = s
  · subst t
    simpa only [c, if_pos rfl] using
      (K.indep s.property).e0Y hp
  · have ht := K.nonempty_of_mem_faces t.property
    refine ⟨t.val.centroidWeights ℝ, ?_,
      t.val.sum_centroidWeights_eq_one_of_nonempty ℝ ht, ?_⟩
    · intro v _
      simp only [Finset.centroidWeights_apply, inv_pos]
      exact_mod_cast ht.card_pos
    · rw [show c t = t.val.centroid ℝ id from if_neg hts,
        Finset.e33 _ ht]
      simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
end Geometry.SimplicialComplex
end
section
open Set
namespace AffineIndependent
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acYK
    {s : Finset E} (hs : Qh ℝ ((↑) : s → E)) (hcard : 3 ≤ s.card) :
    IsConnected (intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
  classical
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  let : Nonempty s := hsne.to_subtype
  have cW : intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
      ⋃ i : s, convexHull ℝ ((s.erase i : Finset E) : Set E) := by
    ext x
    rw [hs.bYE hsne x]
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  have hconn (i : s) : IsConnected (convexHull ℝ ((s.erase i : Finset E) : Set E)) := by
    have hne : (s.erase (i : E)).Nonempty := by
      have hc := Finset.card_erase_of_mem i.property
      exact Finset.card_pos.mp (by omega)
    exact (convex_convexHull ℝ _).isConnected
      (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hne))
  have nZ (i j : s) :
      (convexHull ℝ ((s.erase i : Finset E) : Set E) ∩
        convexHull ℝ ((s.erase j : Finset E) : Set E)).Nonempty := by
    have hpair : ({(i : E), (j : E)} : Finset E).card ≤ 2 := by
      rcases Finset.card_pair_eq_one_or_two (a := (i : E)) (b := (j : E)) with h | h <;> omega
    obtain ⟨v, hv, cUE⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({(i : E), (j : E)} : Finset E).card < s.card by omega)
    have hvi : v ≠ (i : E) := by
      intro h
      exact cUE (by simp [h])
    have hvj : v ≠ (j : E) := by
      intro h
      exact cUE (by simp [h])
    exact ⟨v, subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hvi, hv⟩),
      subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hvj, hv⟩)⟩
  rw [cW]
  exact IsConnected.iUnion_of_reflTransGen hconn
    (fun i j => Relation.ReflTransGen.single (nZ i j))
end AffineIndependent
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem iUn (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) :
    ∃ t ∈ K.faces, t ⊂ s ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨i, hi, hxi⟩ :=
    (AffineIndependent.bYE
      (K.nonempty_of_mem_faces hs) (K.indep hs) x).mp hx
  have hne : (s.erase i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hxi
  exact ⟨s.erase i, K.down_closed hs (Finset.erase_subset i s) hne,
    Finset.erase_ssubset hi, hxi⟩
theorem rmf (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hne : t ≠ s) (hcard : t.card ≤ s.card) :
    convexHull ℝ (t : Set E) ∩ convexHull ℝ (s : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  have kZ : t ∩ s ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro he
    have hst : s ⊆ t := he ▸ Finset.inter_subset_left
    exact hne (Finset.eq_of_subset_of_card_le hst hcard).symm
  intro x hx
  apply (K.indep hs).bGV kZ
  simpa only [Finset.coe_inter] using K.inter_subset_convexHull ht hs hx
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem aaVV
    {X Y A : Type*} [Qc X] [T2Space X] [CompactSpace X]
    [Qc Y] [T2Space Y] [Qc A] [LocallyPathConnectedSpace A]
    {D : Set X} {B M S O K : Set Y} (f : X → Y) (hf : Continuous f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K) (a : A)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M)
    (hcenter : ∀ z, (W z : Y) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (f7U : ∀ b, (W (b,⟨1/2,by norm_num,by norm_num⟩) : Y) ∈ O)
    (y₀ : Y) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (γ : C(unitInterval,X))
    (hstart : f (γ 0) = W (a,⟨1/2,by norm_num,by norm_num⟩))
    (hfinite : ∀ b, (f ⁻¹' {(W (b,⟨1/2,by norm_num,by norm_num⟩) : Y)}).Finite)
    (az2 : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      γ t ∈ D ∧ f (γ t) ∈ connectedComponentIn (M \ S) y₀) :
    ∃ (u : Set A) (_hu : IsOpen u) (ha : a ∈ u)
      (σ : C(u,connectedComponentIn (f ⁻¹' S) (γ 0))),
      (σ ⟨a,ha⟩ : X) = γ 0 ∧
      (∀ b, f (σ b) = W (b,⟨1/2,by norm_num,by norm_num⟩)) ∧ IsPathConnected u := by
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let γ' : C(unitInterval,Y) := ⟨fun t => f (γ t),hf.comp γ.continuous⟩
  have bdS (z : A × unitInterval) : (W z : Y) ∈ S ∩ O ↔ (z.2 : ℝ) = 1/2 := by
    constructor
    · exact fun hz => (hcenter z).mp hz.1
    · intro hz
      have he : z.2 = m := Subtype.ext hz
      refine ⟨(hcenter z).mpr hz,?_⟩
      have hzO := f7U z.1
      change (W (z.1,m) : Y) ∈ O at hzO
      simpa only [← he] using hzO
  obtain ⟨ε,positive,hε,aHu,_hnear,kH⟩ :=
    aaVW W hO hOK inter_subset_right bdS γ'
      (by change f (γ 0) ∈ S ∩ O; rw [hstart]; exact ⟨(hcenter _).mpr rfl,f7U a⟩)
      (fun t ht ht1 hs => (connectedComponentIn_subset (M \ S) y₀ (az2 t ht ht1).2).2 hs.1)
  obtain ⟨u,lo,hi,hu,hau,fuu,hlo,hhi,afm,chy⟩ :=
    qYu W a hO isOpen_univ hcenter ⟨mem_univ _,f7U a⟩
  obtain ⟨δ,hδ,aqE,mNb⟩ := qYv W hO hOK hu γ' (a,m)
    ⟨hau,hlo,hhi⟩ hstart (by change f (γ 0) ∈ O; rw [hstart]; exact f7U a)
  let e := min ε δ
  have he : 0 < e := lt_min hε hδ
  have aSk : e ≤ 1/2 := (min_le_left _ _).trans aHu
  let t₀ : unitInterval := ⟨e/2,by linarith,by linarith⟩
  have ht₀ : 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < e := by
    change 0 < e/2 ∧ e/2 < e
    constructor <;> linarith
  let C : Set Y := (fun z => (W z : Y)) ''
    (u ×ˢ (if positive then Ioo m hi else Ioo lo m))
  have hC : IsPreconnected C := (chy positive).1
  have hCM : C ⊆ M \ S := fun _ hx =>
    ⟨hOM ((chy positive).2 hx).1.2,((chy positive).2 hx).2⟩
  have htC : f (γ t₀) ∈ C := by
    obtain ⟨z,hz,aB0⟩ := mNb t₀ (ht₀.2.trans_le (min_le_right _ _))
    refine ⟨z,⟨hz.1,?_⟩,aB0⟩
    have hs := kH t₀ ht₀.1 (ht₀.2.trans_le (min_le_left _ _)) z aB0
    cases positive
    · exact ⟨hz.2.1,hs⟩
    · exact ⟨hs,hz.2.2⟩
  have kgy : C ⊆ connectedComponentIn (M \ S) y₀ := by
    have hh := hC.subset_connectedComponentIn htC hCM
    rwa [← connectedComponentIn_eq (az2 t₀ ht₀.1 (ht₀.2.trans_le
      (aSk.trans (by norm_num)))).2] at hh
  have hCB : C ⊆ B := kgy.trans hcover
  let d : ℝ := min ((hi : ℝ) - 1/2) (1/2 - (lo : ℝ))
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  let τ (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one
    (if positive then 1/2+t else 1/2-t)
  have gwJ : Continuous τ := by
    unfold τ
    cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have eaJ : τ 0 = m := by
    apply Subtype.ext
    cases positive <;> norm_num [τ,m,projIcc]
  have hτ (t : ℝ) (ht : t ∈ Ioo 0 d) :
      τ t ∈ (if positive then Ioo m hi else Ioo lo m) := by
    have hh : t < (hi : ℝ) - 1/2 := ht.2.trans_le (min_le_left _ _)
    have hl : t < 1/2 - (lo : ℝ) := ht.2.trans_le (min_le_right _ _)
    cases positive
    · have hmem : 1/2-t ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [lo.property.1,ht.1]
      simp only [τ,Bool.false_eq_true,ite_false]
      rw [projIcc_of_mem zero_le_one hmem]
      constructor
      · change (lo : ℝ) < 1/2-t
        linarith
      · change 1/2-t < 1/2
        linarith [ht.1]
    · have hmem : 1/2+t ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hi.property.2,ht.1]
      simp only [τ,ite_true]
      rw [projIcc_of_mem zero_le_one hmem]
      constructor
      · change 1/2 < 1/2+t
        linarith [ht.1]
      · change 1/2+t < (hi : ℝ)
        linarith
  let φ : C(u × ℝ,Y) := ⟨fun z => W (z.1,τ z.2),
    continuous_subtype_val.comp (W.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (gwJ.comp continuous_snd)))⟩
  have crm (b : u) : φ (b,0) = W (b,m) := by change (W (_,τ 0) : Y) = _; rw [eaJ]
  have hφC (b : u) (t : ℝ) (ht : t ∈ Ioo 0 d) : φ (b,t) ∈ C :=
    ⟨(b,τ t),⟨b.property,hτ t ht⟩,rfl⟩
  let : LocallyPathConnectedSpace u := hu.locallyPathConnectedSpace
  obtain ⟨σ,η,hσ,hlim,hη,fcH⟩ := qYU hf H hH
    φ hd (fun b t ht => hCB (hφC b t ht)) (fun b => by rw [crm]; exact hfinite b)
  let a₀ : u := ⟨a,hau⟩
  have hηa : ContinuousOn (fun t : ℝ => η (a₀,t)) (Ioo 0 d) :=
    fcH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨mem_univ _,ht⟩)
  have dN2 : Tendsto (fun t : ℝ => η (a₀,t)) (𝓝[>] 0) (𝓝 (σ a₀)) :=
    (hlim a₀).comp (tendsto_const_nhds.prodMk tendsto_id)
  obtain ⟨ξ,j2r,gz6⟩ := aaVc hd hηa dN2
  have htime (t : unitInterval) (ht : 0 < (t : ℝ)) : d/2 * (t : ℝ) ∈ Ioo 0 d := by
    constructor
    · positivity
    · nlinarith [t.property.2]
  have hξf (t : unitInterval) (ht : 0 < (t : ℝ)) : f (ξ t) = φ (a₀,d/2*t) := by
    rw [gz6 t ht,hη a₀ _ (htime t ht),hH,H.apply_symm_apply]
  have hξD (t : unitInterval) (ht : 0 < (t : ℝ)) : ξ t ∈ D := by
    rw [gz6 t ht,hη a₀ _ (htime t ht)]
    exact (H.symm _).property
  have aaVX : f (ξ 0) = W (a,m) := by rw [j2r,hσ,crm]
  let paths (b : Bool) := if b then ξ else γ
  have arf (b : Bool) : f (paths b 0) = W (a,m) := by
    cases b
    · exact hstart
    · exact aaVX
  have heq := qYt f hf H hH W a hO hOK hOM hcenter
    (f7U a) y₀ hcover paths arf (by rw [arf false]; exact hfinite a)
    (by
      intro b t ht ht1
      cases b
      · exact az2 t ht (ht1.trans (by norm_num))
      · refine ⟨hξD t ht,?_⟩
        change f (ξ t) ∈ _
        rw [hξf t ht]
        exact kgy (hφC a₀ _ (htime t ht))) ε hε positive (by
      intro b t ht hte z hz
      cases b
      · exact kH t ht hte z hz
      · change (W z : Y) = f (ξ t) at hz
        rw [hξf t ht] at hz
        have hv : z = (a,τ (d/2*t)) := W.injective (Subtype.ext hz)
        rw [hv]
        have hs := hτ _ (htime t ht)
        cases positive
        · exact hs.2
        · exact hs.1)
  have cMc : σ a₀ = γ 0 := j2r.symm.trans heq.symm
  let : PreconnectedSpace u := isPreconnected_iff_preconnectedSpace.mp
    fuu.isConnected.isPreconnected
  have aaVY : σ '' univ ⊆ connectedComponentIn (f ⁻¹' S) (γ 0) := by
    apply (isPreconnected_univ.image σ σ.continuous.continuousOn).subset_connectedComponentIn
      ⟨a₀,mem_univ _,cMc⟩
    rintro x ⟨b,_,rfl⟩
    change f (σ b) ∈ S
    rw [hσ,crm]
    exact (hcenter _).mpr rfl
  let σ' : C(u,connectedComponentIn (f ⁻¹' S) (γ 0)) :=
    ⟨fun b => ⟨σ b,aaVY (mem_image_of_mem σ (mem_univ b))⟩,σ.continuous.subtype_mk _⟩
  exact ⟨u,hu,hau,σ',cMc,fun b => (hσ b).trans (crm b),fuu⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem aaV8
    {P X Y A : Type*} [Qc P]
    [Qc X] [T2Space X] [CompactSpace X]
    [Qc Y] [T2Space Y] [Qc A] [LocallyPathConnectedSpace A]
    {D : Set X} {B M S O K : Set Y} (f : X → Y) (hf : Continuous f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M)
    (hcenter : ∀ z, (W z : Y) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (y₀ : Y) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (Γ : C(P × unitInterval,X))
    (hzero : ∀ p, f (Γ (p,0)) ∈ S)
    (hfinite : ∀ p, (f ⁻¹' {f (Γ (p,0))}).Finite)
    (az2 : ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (p,t) ∈ D ∧ f (Γ (p,t)) ∈ connectedComponentIn (M \ S) y₀)
    (hinj : Function.Injective (fun p => Γ (p,0)))
    (p : P) (hp : f (Γ (p,0)) ∈ O) :
    ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ InjOn (fun q => f (Γ (q,0))) V := by
  let Γ' : C(P × unitInterval,Y) := ⟨fun z => f (Γ z),hf.comp Γ.continuous⟩
  obtain ⟨V,ε,positive,hV,hpV,hε,_hεhalf,iJ,kH⟩ :=
    qYM W hO hOK hcenter Γ'
      (fun q t ht ht1 => (connectedComponentIn_subset (M \ S) y₀ (az2 q t ht ht1).2).2)
      p hp
  refine ⟨V,hV,hpV,?_⟩
  intro q hq w hw hqw
  have hqO : f (Γ (q,0)) ∈ O := iJ q hq 0 hε
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let z := W.symm ⟨f (Γ (q,0)),hOK hqO⟩
  have hz : z.2 = m := by
    apply Subtype.ext
    apply (hcenter z).mp
    simpa only [z,W.apply_symm_apply] using hzero q
  have hWq : (W (z.1,m) : Y) = f (Γ (q,0)) := by
    rw [← hz]
    exact congrArg Subtype.val (W.apply_symm_apply _)
  let η (v : P) : C(unitInterval,X) :=
    ⟨fun t => Γ (v,t),Γ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let paths (b : Bool) := if b then η w else η q
  have hstart (b : Bool) : f (paths b 0) = W (z.1,m) := by
    cases b
    · exact hWq.symm
    · exact hqw.symm.trans hWq.symm
  apply hinj
  exact qYt f hf H hH W z.1 hO hOK hOM
    hcenter (hWq.symm ▸ hqO) y₀ hcover paths hstart (hfinite q)
    (by
      intro b t ht ht1
      cases b
      · exact az2 q t ht (ht1.trans (by norm_num))
      · exact az2 w t ht (ht1.trans (by norm_num)))
    ε hε positive (by
      intro b t ht hte v hv
      cases b
      · exact kH q hq t ht hte v hv
      · exact kH w hw t ht hte v hv)
end PoincareMT.aY.aeQ
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY.ash
variable {V E : Type*} [Qb V] [Qe ℝ V]
  [Qb E] [Qe ℝ E]
theorem acFR
    (G : V →ᴬ[ℝ] E) {S W : Set V} (hS : Convex ℝ S)
    {q : V} (hq : q ∈ S) (hW : IsOpen W) (hqW : q ∈ W)
    (C : AffineSubspace ℝ E) (hlocal : MapsTo G (S ∩ W) C) :
    MapsTo G S C := by
  intro x hx
  have hqC : G q ∈ C := hlocal ⟨hq, hqW⟩
  have hc : Continuous (fun r : ℝ ↦ AffineMap.lineMap q x r) := by
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have iJ : ∀ᶠ r in 𝓝[>] (0 : ℝ), AffineMap.lineMap q x r ∈ W := by
    have h := hc.continuousAt.tendsto.eventually
      (show W ∈ 𝓝 (AffineMap.lineMap q x (0 : ℝ)) by simpa using hW.mem_nhds hqW)
    exact h.filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hrW, hrpos, hrlt⟩ := (iJ.and (hpos.and hlt)).exists
  have hrS : AffineMap.lineMap q x r ∈ S :=
    hS.segment_subset hq hx (lineMap_mem_segment ℝ q x ⟨hrpos.le, hrlt.le⟩)
  have hrC : AffineMap.lineMap (G q) (G x) r ∈ C := by
    have hG : G (AffineMap.lineMap q x r) = AffineMap.lineMap (G q) (G x) r :=
      G.toAffineMap.apply_lineMap q x r
    rw [← hG]
    exact hlocal ⟨hrS, hrW⟩
  have hext := AffineMap.lineMap_mem r⁻¹ hqC hrC
  simpa [AffineMap.lineMap_lineMap_right, ne_of_gt hrpos] using hext
theorem acFS [FiniteDimensional ℝ V]
    [Qg V] [Qg E]
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ V)
    {T U : Finset E} (hTf : T ∈ K.faces) (hUf : U ∈ K.faces)
    (hTc : T.card = 3) (hUc : U.card = 3)
    {t : Finset V} (ht : t ∈ L.faces) (htc : t.card = 3)
    (G : V →ᴬ[ℝ] E)
    (hi : InjOn G (convexHull ℝ (t : Set V)))
    (hT : MapsTo G (convexHull ℝ (t : Set V)) (convexHull ℝ (T : Set E)))
    {q : V} (hq : q ∈ convexHull ℝ (t : Set V))
    {W : Set V} (hW : IsOpen W) (hqW : q ∈ W)
    (hU : MapsTo G (convexHull ℝ (t : Set V) ∩ W) (convexHull ℝ (U : Set E))) :
    T = U := by
  have hlocal : MapsTo G (convexHull ℝ (t : Set V) ∩ W)
      (affineSpan ℝ ((T ∩ U : Finset E) : Set E)) := by
    intro x hx
    apply convexHull_subset_affineSpan
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hTf hUf]
    exact ⟨hT hx.1, hU hx⟩
  have kL := acFR G (convex_convexHull ℝ _) hq hW hqW
    (affineSpan ℝ ((T ∩ U : Finset E) : Set E)) hlocal
  have hind := G.toAffineMap.c4o
    (p := ((↑) : t → V)) (L.indep ht) (by rwa [Subtype.range_coe])
  have himage : Qh ℝ ((↑) : (t.image G) → E) := by
    have hr : range (G.toAffineMap ∘ ((↑) : t → V)) = (t.image G : Set E) := by
      rw [Finset.coe_image, range_comp, Subtype.range_coe]
      rfl
    have h := hind.range
    change Qh ℝ ((↑) : range (G.toAffineMap ∘ ((↑) : t → V)) → E) at h
    rwa [hr] at h
  have hsubset : (t.image G : Set E) ⊆ affineSpan ℝ ((T ∩ U : Finset E) : Set E) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact kL (subset_convexHull ℝ _ hx)
  have hcard := himage.card_le_card_of_subset_affineSpan hsubset
  have acFT : (t.image G).card = t.card :=
    Finset.card_image_of_injOn (hi.mono (subset_convexHull ℝ _))
  rw [acFT, htc] at hcard
  have hinter : T ∩ U = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact Finset.eq_of_subset_of_card_le
    (hinter ▸ Finset.inter_subset_right) (by omega)
theorem acCK [FiniteDimensional ℝ V]
    [Qg V] [Qg E]
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ V)
    {T U : Finset E} (hTf : T ∈ K.faces) (hUf : U ∈ K.faces)
    (hTc : T.card = 3) (hUc : U.card = 3)
    {t : Finset V} (ht : t ∈ L.faces) (htc : t.card = 3)
    (F : V → E) (hF : L.n9 F)
    (hi : InjOn F (convexHull ℝ (t : Set V)))
    (hT : MapsTo F (convexHull ℝ (t : Set V)) (convexHull ℝ (T : Set E)))
    {q : V} (hq : q ∈ convexHull ℝ (t : Set V))
    {W : Set V} (hW : IsOpen W) (hqW : q ∈ W)
    (hU : MapsTo F (convexHull ℝ (t : Set V) ∩ W) (convexHull ℝ (U : Set E))) :
    T = U := by
  obtain ⟨G, hG⟩ := hF t ht
  apply acFS K L hTf hUf hTc hUc ht htc G
  · intro x hx y hy hxy
    exact hi hx hy ((hG hx).trans (hxy.trans (hG hy).symm))
  · intro x hx
    rw [← hG hx]
    exact hT hx
  · exact hq
  · exact hW
  · exact hqW
  · intro x hx
    rw [← hG hx.1]
    exact hU hx
end PoincareMT.aY.ash
end
section
open Set Metric
open scoped OnePoint
namespace cxa
variable {E X : Type*} [Qb E] [Qe ℝ E]
  [Qc X]
theorem absk
    (e : Qd (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) {A B : Set X}
    (hcover : A ∪ range (a4W e hes) ∪ B = univ)
    (bVa : ∀ z, a4W e hes z ∈ A ↔ (z.2 : ℝ) = -1)
    (dZK : ∀ z, a4W e hes z ∈ B ↔ (z.2 : ℝ) = 1)
    (q : X → OnePoint E)
    (hqA : ∀ x ∈ A, q x = ((0 : E) : OnePoint E))
    (hqB : ∀ x ∈ B, q x = ∞)
    (hqC : ∀ z, q (a4W e hes z) = bux z) :
    (∀ x, q x = ((0 : E) : OnePoint E) ↔ x ∈ A) ∧
      (∀ x, q x = ∞ ↔ x ∈ B) ∧
      ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  have hzero (x : X) : q x = ((0 : E) : OnePoint E) ↔ x ∈ A := by
    constructor
    · intro hx
      have hxc : x ∈ A ∪ range (a4W e hes) ∪ B :=
        hcover.symm.subset (mem_univ x)
      rcases hxc with (hxA | ⟨z, rfl⟩) | hxB
      · exact hxA
      · exact (bVa z).mpr ((eDU z).mp ((hqC z).symm.trans hx))
      · exact False.elim (OnePoint.infty_ne_coe (0 : E) ((hqB x hxB).symm.trans hx))
    · exact hqA x
  have hinfty (x : X) : q x = ∞ ↔ x ∈ B := by
    constructor
    · intro hx
      have hxc : x ∈ A ∪ range (a4W e hes) ∪ B :=
        hcover.symm.subset (mem_univ x)
      rcases hxc with (hxA | ⟨z, rfl⟩) | hxB
      · exact False.elim (OnePoint.coe_ne_infty (0 : E) ((hqA x hxA).symm.trans hx))
      · exact (dZK z).mpr ((eDV z).mp ((hqC z).symm.trans hx))
      · exact hxB
    · exact hqB x
  refine ⟨hzero, hinfty, ?_⟩
  intro x y
  constructor
  · intro hxy
    by_cases hxA : x ∈ A
    · exact Or.inr (Or.inl ⟨hxA, (hzero y).mp (hxy.symm.trans (hqA x hxA))⟩)
    by_cases hxB : x ∈ B
    · exact Or.inr (Or.inr ⟨hxB, (hinfty y).mp (hxy.symm.trans (hqB x hxB))⟩)
    have hyA : y ∉ A := fun hy => hxA ((hzero x).mp (hxy.trans (hqA y hy)))
    have hyB : y ∉ B := fun hy => hxB ((hinfty x).mp (hxy.trans (hqB y hy)))
    have hxC : x ∈ range (a4W e hes) :=
      ((hcover.symm.subset (mem_univ x)).resolve_right hxB).resolve_left hxA
    have hyC : y ∈ range (a4W e hes) :=
      ((hcover.symm.subset (mem_univ y)).resolve_right hyB).resolve_left hyA
    obtain ⟨z, rfl⟩ := hxC
    obtain ⟨w, rfl⟩ := hyC
    have aA8 : bux z = bux w :=
      (hqC z).symm.trans (hxy.trans (hqC w))
    rcases (absW z w).mp aA8 with hzw | ⟨hz, hw⟩ | ⟨hz, hw⟩
    · exact Or.inl (congrArg (a4W e hes) hzw)
    · exact Or.inr (Or.inl ⟨(bVa z).mpr hz, (bVa w).mpr hw⟩)
    · exact Or.inr (Or.inr ⟨(dZK z).mpr hz, (dZK w).mpr hw⟩)
  · rintro (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rfl
    · exact (hqA x hx).trans (hqA y hy).symm
    · exact (hqB x hx).trans (hqB y hy).symm
end cxa
end
section
open Set Metric
namespace ContinuousMap
variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [Qc Y] [T2Space Y] [RegularSpace Y]
theorem absf (q : C(X, Y))
    (hq : Function.Surjective q) (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (eX : X ≃ₜ sphere (0 : Qa ℝ (Fin 4)) 1)
    (eY : Y ≃ₜ sphere (0 : Qa ℝ (Fin 4)) 1)
    (p : X) (hpa : q p ≠ a) (hpb : q p ≠ b)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hAU : q ⁻¹' {a} ⊆ U) (hBV : q ⁻¹' {b} ⊆ V) :
    ∃ K L : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, IsCompact (L n)) ∧
      (∀ n, K (n + 1) ⊆ interior (K n)) ∧
      (∀ n, L (n + 1) ⊆ interior (L n)) ∧
      (∀ n, aPk (Fin 3 → ℝ) (K n) (frontier (K n))) ∧
      (∀ n, aPk (Fin 3 → ℝ) (L n) (frontier (L n))) ∧
      Disjoint (K 0) (L 0) ∧ K 0 ⊆ U ∧ L 0 ⊆ V ∧
      (⋂ n, K n) = q ⁻¹' {a} ∧ (⋂ n, L n) = q ⁻¹' {b} := by
  obtain ⟨C, hCs, hCt⟩ := eX.rdb p
  obtain ⟨D, hDs, hDt⟩ := eY.rdb (q p)
  have absh (x y : X) : q x = q y ↔ x = y ∨
      (q x = b ∧ q y = b) ∨ (q x = a ∧ q y = a) :=
    (abD x y).trans (or_congr Iff.rfl or_comm)
  have hA : IsClosed (q ⁻¹' {a}) := isClosed_singleton.preimage q.continuous
  have hB : IsClosed (q ⁻¹' {b}) := isClosed_singleton.preimage q.continuous
  have bz7 : (q ⁻¹' {a}).Nonempty := hq a
  have bu2 : (q ⁻¹' {b}).Nonempty := hq b
  have kFU : ∀ W : Set X, IsOpen W → q ⁻¹' {a} ⊆ W →
      ∃ K : Set X, IsCompact K ∧ q ⁻¹' {a} ⊆ interior K ∧ K ⊆ W ∧
        aPk (Fin 3 → ℝ) K (frontier K) := by
    intro W hW hAW
    exact q.rdc hq b a hab.symm absh
      p hpb hpa C hCs hCt D hDs hDt hW hAW
  have kFW : ∀ W : Set X, IsOpen W → q ⁻¹' {b} ⊆ W →
      ∃ K : Set X, IsCompact K ∧ q ⁻¹' {b} ⊆ interior K ∧ K ⊆ W ∧
        aPk (Fin 3 → ℝ) K (frontier K) := by
    intro W hW hBW
    exact q.rdc hq a b hab abD
      p hpa hpb C hCs hCt D hDs hDt hW hBW
  obtain ⟨K, hK, _, iV2, f71, hK0, hKA⟩ :=
    rdd hA bz7 kFU hU hAU
  obtain ⟨L, hL, _, iV3, f9X, hL0, hLB⟩ :=
    rdd hB bu2 kFW hV hBV
  exact ⟨K, L, hK, hL, iV2, iV3, f71, f9X,
    hUV.mono hK0 hL0, hK0, hL0, hKA, hLB⟩
end ContinuousMap
end
section
open Set NormedSpace
namespace PoincareMT.aY.Smoothing
variable {n : ℕ}
theorem koU (v : (bbA n).cjq ℂ)
    (hzero : a9I v 0 = 1) (i : Fin (n + 3)) :
    Circle.exp (a9H (bHi v) i) = a9I v i := by
  induction i using Fin.induction with
  | zero => rw [koN, Circle.exp_zero, hzero]
  | succ i ih =>
      rw [fxZ, Circle.exp_add, ih]
      simpa only [bHi, Fin.coeSucc_eq_succ] using
        Circle.iZt (a9I v i.castSucc)
          (a9I v (i.castSucc + 1))
theorem abUr (v : (bbA n).cjq ℂ)
    (hzero : a9I v 0 = 1) : Circle.exp (∑ i, bHi v i) = 1 := by
  rw [← iZs, Circle.exp_add, koU v hzero]
  simpa only [bHi, Fin.last_add_one, hzero] using
    Circle.iZt (a9I v (Fin.last (n + 2)))
      (a9I v (Fin.last (n + 2) + 1))
theorem abUs
    (v : (bbA n).cjq ℂ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta)
    (i : Fin (n + 3)) : a9H (bHi v) i < 2 * Real.pi := by
  induction i using Fin.induction with
  | zero => rw [koN]; positivity
  | succ i ih =>
      by_cases hi0 : i.castSucc = 0
      · rw [fxZ, hi0, koN, zero_add]
        linarith [(gcG v 0).2, Real.pi_pos]
      · by_contra hlt
        have tW := le_of_not_gt hlt
        have o8 : a9H (bHi v) i.succ -
            a9H (bHi v) i.castSucc = bHi v i.castSucc := by
          rw [fxZ]
          ring
        have hpos : a9H (bHi v) i.castSucc <
            a9H (bHi v) i.succ := by
          have hp := m7H v lX hzero hone i.castSucc
          linarith
        have tO : a9H (bHi v) i.succ -
            a9H (bHi v) i.castSucc < Real.pi := by
          rw [o8]
          exact (gcG v i.castSucc).2
        have hmem : (Circle.exp (2 * Real.pi) : ℂ) ∈ NormedSpace.normalize ''
            segment ℝ (Circle.exp (a9H (bHi v) i.castSucc) : ℂ)
              (Circle.exp (a9H (bHi v) i.succ)) := by
          rw [Complex.koM hpos tO]
          exact ⟨2 * Real.pi, ⟨ih.le, tW⟩, rfl⟩
        rw [Circle.exp_two_pi, koU v hzero,
          koU v hzero] at hmem
        have rP := (m7G v i.castSucc 0).mp
          (by simpa only [Fin.coeSucc_eq_succ, hzero] using hmem)
        rcases rP with he | he
        · exact hi0 he.symm
        · exact Fin.succ_ne_zero i (by simpa only [Fin.coeSucc_eq_succ] using he.symm)
theorem abUt (v : (bbA n).cjq ℂ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta) :
    (∑ i, bHi v i) = 2 * Real.pi := by
  have mo : 0 < ∑ i, bHi v i :=
    Finset.sum_pos (fun i _ => m7H v lX hzero hone i) Finset.univ_nonempty
  have hbound : (∑ i, bHi v i) < 3 * Real.pi := by
    have hlast := abUs v lX hzero hone (Fin.last (n + 2))
    have o8 := (gcG v (Fin.last (n + 2))).2
    linarith [iZs (bHi v)]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (abUr v hzero)
  have a2D : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hmlt : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
  have afAt : (0 : ℤ) < m := by exact_mod_cast a2D
  have afAu : m < (2 : ℤ) := by exact_mod_cast hmlt
  have l9F : m = 1 := by omega
  simpa only [l9F, Int.cast_one, one_mul] using hm
theorem rnd
    (v : (bbA n).cjq ℂ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta) :
    bHi v ∈ a0f n theta :=
  ⟨fun i => ⟨m7H v lX hzero hone i, (gcG v i).2⟩,
    abUt v lX hzero hone, rnl v lX hzero hone⟩
theorem abT2
    (v : (bbA n).cjq ℂ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta) :
    bzt ⟨bHi v, rnd v lX hzero hone⟩ =
      v.val.val := by
  funext i
  exact congrArg (fun z : Circle => (z : ℂ)) (koU v hzero i)
end PoincareMT.aY.Smoothing
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
omit [FiniteDimensional ℝ E] in
theorem m3t (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) :
    Finite (K.dtv A).ConnectedComponent := by
  let : Finite (K.cpa A) := (K.mIu A hK).to_subtype
  infer_instance
end Geometry.SimplicialComplex
end
section
open Set Filter Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem aadN
    {E H M : Type*} [Qb E] [Qe ℝ E]
    [Qc H] (I : ModelWithCorners ℝ E H)
    [Qc M] [Qi H M] [Nonempty M]
    {Q Z : l5}
    (q : M → Q.carrier) (f : M → Z.carrier)
    (hq : IsLocalDiffeomorph I (𝓡 3) ∞ q)
    (hf : IsLocalDiffeomorph I (𝓡 3) ∞ f)
    {C : Set M} (hC : IsOpen C)
    (hfibers : ∀ x ∈ C, ∀ y ∈ C, q x = q y ↔ f x = f y) :
    ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) Q.carrier Z.carrier ∞,
      e.source = q '' C ∧ e.target = f '' C ∧
        ∀ x ∈ C, e (q x) = f x := by
  classical
  let x₀ : M := Classical.choice inferInstance
  let lq (y : Q.carrier) : M := if h : y ∈ q '' C then h.choose else x₀
  let lf (y : Z.carrier) : M := if h : y ∈ f '' C then h.choose else x₀
  have hlq (y : Q.carrier) (hy : y ∈ q '' C) : lq y ∈ C ∧ q (lq y) = y := by
    simpa only [lq, dif_pos hy] using hy.choose_spec
  have hlf (y : Z.carrier) (hy : y ∈ f '' C) : lf y ∈ C ∧ f (lf y) = y := by
    simpa only [lf, dif_pos hy] using hy.choose_spec
  let F : Q.carrier → Z.carrier := f ∘ lq
  let G : Z.carrier → Q.carrier := q ∘ lf
  have hF (x : M) (hx : x ∈ C) : F (q x) = f x := by
    have h := hlq (q x) (mem_image_of_mem q hx)
    exact (hfibers _ h.1 x hx).mp h.2
  have hG (x : M) (hx : x ∈ C) : G (f x) = q x := by
    have h := hlf (f x) (mem_image_of_mem f hx)
    exact (hfibers _ h.1 x hx).mpr h.2
  have hFs : Qf (𝓡 3) (𝓡 3) ∞ F (q '' C) := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    let h := hq x
    have hi : h.localInverse (q x) = x := h.localInverse_left_inv h.localInverse_mem_target
    have hs := hf.contMDiff.contMDiffAt.comp (q x) h.localInverse_contMDiffAt
    apply hs.congr_of_eventuallyEq
    have hmem : h.localInverse ⁻¹' C ∈ 𝓝 (q x) :=
      h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (hC.mem_nhds (hi.symm ▸ hx))
    filter_upwards [hmem, h.localInverse.open_source.mem_nhds h.localInverse_mem_source]
      with y hy hyS
    have he := hF (h.localInverse y) hy
    rw [h.localInverse_right_inv hyS] at he
    exact he
  have hGs : Qf (𝓡 3) (𝓡 3) ∞ G (f '' C) := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    let h := hf x
    have hi : h.localInverse (f x) = x := h.localInverse_left_inv h.localInverse_mem_target
    have hs := hq.contMDiff.contMDiffAt.comp (f x) h.localInverse_contMDiffAt
    apply hs.congr_of_eventuallyEq
    have hmem : h.localInverse ⁻¹' C ∈ 𝓝 (f x) :=
      h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (hC.mem_nhds (hi.symm ▸ hx))
    filter_upwards [hmem, h.localInverse.open_source.mem_nhds h.localInverse_mem_source]
      with y hy hyS
    have he := hG (h.localInverse y) hy
    rw [h.localInverse_right_inv hyS] at he
    exact he
  refine ⟨{
    toFun := F
    invFun := G
    source := q '' C
    target := f '' C
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hq.isLocalHomeomorph.isOpenMap C hC
    open_target := hf.isLocalHomeomorph.isOpenMap C hC
    contMDiffOn_toFun := hFs
    contMDiffOn_invFun := hGs }, rfl, rfl, hF⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF x hx]
    exact mem_image_of_mem f hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hG x hx]
    exact mem_image_of_mem q hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF x hx, hG x hx]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hG x hx, hF x hx]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
noncomputable def aAq (x : cZ) : aZ := by
  classical
  exact if hx : x = 0 then
    ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  else
    ⟨‖x‖⁻¹ • x, by
      simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩
theorem iKC {x : cZ} (hx : x ≠ 0) :
    (aAq x).val = ‖x‖⁻¹ • x := by
  simp [aAq, hx]
theorem cLi (x : cZ) :
    ‖x‖ • (aAq x).val = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [iKC hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
theorem efF (z : aZ) {t : ℝ} (ht : 0 < t) :
    aAq (t • z.val) = z := by
  have hz : ‖z.val‖ = 1 := by simp
  have hzn : z.val ≠ 0 := by
    intro h
    simpa [h] using hz
  apply Subtype.ext
  rw [iKC (smul_ne_zero ht.ne' hzn), norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, hz, mul_one, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]
theorem f4U :
    Qf (𝓡 3) (𝓡 2) ∞ aAq ({0}ᶜ : Set cZ) := by
  let U : TopologicalSpace.Opens cZ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hvec : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun x : U => ‖x.val‖⁻¹ • x.val) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := U)
      (f := fun y : cZ => ‖y‖⁻¹ • y)).mpr
    have hx : x.val ≠ 0 := x.property
    have h : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖⁻¹ • y) x.val :=
      ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    exact h.contMDiffAt
  have hmem : ∀ x : U, ‖x.val‖⁻¹ • x.val ∈ Metric.sphere (0 : cZ) 1 := by
    intro x
    have hx : x.val ≠ 0 := x.property
    simp [norm_smul, norm_ne_zero_iff.mpr hx]
  have aaW := hvec.codRestrict_sphere (n := 2) hmem
  have heq : (Set.codRestrict (fun x : U => ‖x.val‖⁻¹ • x.val) _ hmem) =
      (fun x : U => aAq x.val) := by
    funext x
    apply Subtype.ext
    exact (iKC x.property).symm
  rw [heq] at aaW
  intro x hx
  have h := aaW.contMDiffAt (x := (⟨x, hx⟩ : U))
  exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
theorem aaap {r : ℝ} (hr : 0 < r) {U : Set cZ}
    (hU : IsOpen U) (hsub : Metric.sphere 0 r ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ c < r ∧ {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆ U := by
  have hcompact := isCompact_sphere (0 : cZ) r
  obtain ⟨d, hd, hthick⟩ := hcompact.exists_thickening_subset_open hU hsub
  obtain ⟨c, hc, faE⟩ := exists_between (lt_min hd hr)
  have hcd : c < d := faE.trans_le (min_le_left d r)
  have hcr : c < r := faE.trans_le (min_le_right d r)
  refine ⟨c, hc, hcr, ?_⟩
  intro x hx
  have hxn : 0 < ‖x‖ := by linarith [hx.1]
  have hnorm : ‖(aAq x).val‖ = 1 := by simp
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨r • (aAq x).val, ?_, ?_⟩
  · simp [norm_smul, abs_of_pos hr, hnorm]
  · have heq : x - r • (aAq x).val =
        (‖x‖ - r) • (aAq x).val := by
      rw [sub_smul, cLi]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, hnorm, mul_one, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
noncomputable def bM8 (r c : ℝ) (z : e8) : cZ :=
  (r - c * z.2) • z.1.val
noncomputable def eZG (r c : ℝ) (x : cZ) : e8 :=
  (aAq x, (r - ‖x‖) / c)
theorem qGj (r c : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (bM8 r c) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hrad : ContDiff ℝ ∞ (fun s : ℝ => r - c * s) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun z : aZ => z.val) :=
    contMDiff_coe_sphere
  exact (hrad.contMDiff.comp contMDiff_snd).smul (hcoe.comp contMDiff_fst)
theorem qGk (r c : ℝ) :
    Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (eZG r c)
      ({0}ᶜ : Set cZ) := by
  apply f4U.prodMk
  intro x hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x :=
    contDiffAt_norm ℝ hx
  exact ((contDiffAt_const.sub hnorm).div_const c).contMDiffAt.contMDiffWithinAt
theorem qGl {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    Set.LeftInvOn (eZG r c) (bM8 r c)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  rintro ⟨z, s⟩ hs
  have ht : 0 < r - c * s := by nlinarith [hs.2.2]
  apply Prod.ext
  · exact efF z ht
  · change (r - ‖(r - c * s) • z.val‖) / c = s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, show ‖z.val‖ = 1 by simp, mul_one]
    field_simp
    ring
theorem aaaq {r c : ℝ} (hc : 0 < c) :
    Function.LeftInverse (bM8 r c) (eZG r c) := by
  intro x
  change (r - c * ((r - ‖x‖) / c)) • (aAq x).val = x
  rw [mul_div_cancel₀ _ hc.ne', sub_sub_cancel, cLi]
theorem mAr {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    {z : e8} (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    ‖bM8 r c z‖ = r - c * z.2 := by
  have ht : 0 < r - c * z.2 := by nlinarith [hz.2.2]
  simp [bM8, norm_smul, abs_of_pos ht]
theorem dXc {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    {z : e8} (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    r - c < ‖bM8 r c z‖ ∧ ‖bM8 r c z‖ < r + c := by
  rw [mAr hc hcr hz]
  constructor <;> nlinarith [hz.2.1, hz.2.2]
theorem aaar {r c : ℝ} (hc : 0 < c) {x : cZ}
    (hx : r - c < ‖x‖ ∧ ‖x‖ < r + c) :
    eZG r c x ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · change -1 < (r - ‖x‖) / c
    exact (lt_div_iff₀ hc).mpr (by linarith [hx.2])
  · change (r - ‖x‖) / c < 1
    exact (div_lt_iff₀ hc).mpr (by linarith [hx.1])
theorem mAs {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    bM8 r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) =
      {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact dXc hc hcr hz
  · intro hx
    exact ⟨eZG r c x, aaar hc hx, aaaq hc x⟩
end PoincareMT.M38
end
section
open Set
open scoped ContDiff
namespace PoincareMT.M38
noncomputable def aFY : ℝ ≃o ℝ :=
  (OrderIso.subRight (1 / 2 : ℝ)).trans
    ((OrderIso.divRight₀ 2 (by norm_num)).trans
      ((dfO (3 / 2) 1 (by norm_num) (by norm_num)).trans
        ((OrderIso.mulLeft₀ 2 (by norm_num)).trans (OrderIso.subRight (1 / 2)))))
theorem kao (t : ℝ) :
    aFY t =
      2 * bDN (3 / 2) 1 ((t - 1 / 2) / 2) - 1 / 2 := rfl
theorem aae1 (t : ℝ) :
    aFY.symm t =
      2 * (dfO (3 / 2) 1 (by norm_num) (by norm_num)).symm
        ((t + 1 / 2) / 2) + 1 / 2 := by
  apply aFY.injective
  rw [OrderIso.apply_symm_apply, kao]
  have harg : (2 * (dfO (3 / 2) 1 (by norm_num) (by norm_num)).symm
      ((t + 1 / 2) / 2) + 1 / 2 - 1 / 2) / 2 =
      (dfO (3 / 2) 1 (by norm_num) (by norm_num)).symm
        ((t + 1 / 2) / 2) := by ring
  rw [harg, ← qH4 (3 / 2) 1 (by norm_num) (by norm_num),
    OrderIso.apply_symm_apply]
  ring
theorem kap : ContDiff ℝ ∞ aFY := by
  change ContDiff ℝ ∞ (fun t : ℝ =>
    2 * bDN (3 / 2) 1 ((t - 1 / 2) / 2) - 1 / 2)
  exact (contDiff_const.mul ((iLk (3 / 2) 1).comp
    ((contDiff_id.sub contDiff_const).div_const 2))).sub contDiff_const
theorem qFJ :
    ContDiff ℝ ∞ aFY.symm := by
  simp_rw [show (aFY.symm : ℝ → ℝ) =
    (fun t : ℝ => 2 * (dfO (3 / 2) 1 (by norm_num) (by norm_num)).symm
      ((t + 1 / 2) / 2) + 1 / 2) from funext aae1]
  exact (contDiff_const.mul ((qH5
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)).comp
    ((contDiff_id.add contDiff_const).div_const 2))).add contDiff_const
theorem qFK (t : ℝ) (ht : t ≤ 1) :
    aFY t = t - 1 := by
  rw [kao,
    kaU (3 / 2) 1 _ (by linarith)]
  ring
@[simp] theorem mA2 : aFY 1 = 0 := by
  rw [qFK 1 le_rfl]
  norm_num
theorem mBr (t : ℝ) (ht : 3 / 2 ≤ t) :
    aFY t = t := by
  rw [kao,
    kaV (3 / 2) 1 _ (by linarith)]
  ring
theorem qIQ (t : ℝ) (ht : 3 / 2 ≤ t) :
    aFY.symm t = t := by
  apply aFY.injective
  rw [OrderIso.apply_symm_apply, mBr t ht]
theorem fsh (t : ℝ) :
    0 < aFY t ↔ 1 < t := by
  rw [← mA2, aFY.lt_iff_lt]
theorem mBs {t : ℝ} (ht : 0 < t) :
    1 < aFY.symm t := by
  apply (fsh _).mp
  rwa [OrderIso.apply_symm_apply]
theorem mBt (f : ℝ → ℝ) (x : cZ)
    (hx : 0 < ‖x‖) (hf : 0 < f ‖x‖) : ‖bwF f x‖ = f ‖x‖ := by
  rw [bwF, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hf hx), div_mul_cancel₀ _ hx.ne']
theorem qIR (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : cZ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (bwF f) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x := contDiffAt_norm ℝ hx
  exact ((hf.contDiffAt.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
theorem qIS (e : ℝ ≃o ℝ) (x : cZ)
    (hx : 0 < ‖x‖) (he : 0 < e ‖x‖) :
    bwF e.symm (bwF e x) = x := by
  rw [bwF, mBt e x hx he, OrderIso.symm_apply_apply,
    bwF, smul_smul]
  have hscalar : (‖x‖ / e ‖x‖) * (e ‖x‖ / ‖x‖) = 1 := by
    field_simp [he.ne', hx.ne']
  rw [hscalar, one_smul]
noncomputable def cUR : cZ → cZ :=
  bwF aFY
noncomputable def dHB : cZ → cZ :=
  bwF aFY.symm
theorem qIT {x : cZ} (hx : 1 < ‖x‖) :
    ‖cUR x‖ = aFY ‖x‖ :=
  mBt _ _ (by linarith) ((fsh _).mpr hx)
theorem qIU {x : cZ} (hx : 0 < ‖x‖) :
    ‖dHB x‖ = aFY.symm ‖x‖ :=
  mBt _ _ hx (by
    have := mBs hx
    linarith)
theorem aae2 {x : cZ} (hx : 1 < ‖x‖) :
    dHB (cUR x) = x :=
  qIS _ _ (by linarith) ((fsh _).mpr hx)
theorem aae3 {x : cZ} (hx : 0 < ‖x‖) :
    cUR (dHB x) = x :=
  qIS aFY.symm _ hx (by
    have := mBs hx
    linarith)
theorem aae4 :
    ContDiffOn ℝ ∞ cUR {x | 1 < ‖x‖} := by
  intro x hx
  exact (qIR _ kap x
    (norm_pos_iff.mp (by change 1 < ‖x‖ at hx; linarith))).contDiffWithinAt
theorem aae5 : ContDiffOn ℝ ∞ dHB {x | 0 < ‖x‖} := by
  intro x hx
  exact (qIR _ qFJ x
    (norm_pos_iff.mp hx)).contDiffWithinAt
theorem aae6 {x : cZ} (hx : 3 / 2 ≤ ‖x‖) :
    cUR x = x := by
  simpa only [one_smul, cUR] using iLl aFY 1 x
    (by simpa only [one_mul] using mBr ‖x‖ hx)
theorem aae7 {x : cZ} (hx : 3 / 2 ≤ ‖x‖) :
    dHB x = x := by
  simpa only [one_smul, dHB] using iLl aFY.symm 1 x
    (by simpa only [one_mul] using qIQ ‖x‖ hx)
end PoincareMT.M38
end
section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M38
theorem qEX (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (aav A) := by
  rw [mzE]
  exact contMDiff_iff_contDiff.mpr A.1.toEuclideanLin.toContinuousLinearMap.contDiff
theorem z7R (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    aav A 0 = 0 := by
  rw [mzE]
  exact map_zero _
theorem z7S (g₀ : k5)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (γ : ℝ → cZ) (a b : ℝ)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b)) :
    g₀.metric.pathELength (aav A ∘ γ) a b =
      g₀.metric.pathELength γ a b := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 3) (aav A ∘ γ) a b =
    Manifold.pathELength (𝓡 3) γ a b
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ t :=
    hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (aav A ∘ γ) t 1 =
      mfderiv (𝓡 3) (𝓡 3) (aav A) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
    exact congrArg (fun f => f 1)
      (mfderiv_comp t ((qEX A).mdifferentiableAt (by simp))
        (hγt.mdifferentiableAt (by simp)))
  rw [hchain]
  change ENNReal.ofReal (Real.sqrt (g₀.metric.inner (aav A (γ t))
    (mfderiv (𝓡 3) (𝓡 3) (aav A) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1))
    (mfderiv (𝓡 3) (𝓡 3) (aav A) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)))) =
    ENNReal.ofReal (Real.sqrt (g₀.metric.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)))
  rw [g₀.apb]
theorem z7T (g₀ : k5)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : cZ) :
    g₀.metric.edist (aav A x) (aav A y) ≤
      g₀.metric.edist x y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : cZ → Type _) :=
    ⟨g₀.metric.toRiemannianMetric⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hr
  have alH : ContMDiff (𝓡 3) (𝓡 3) 1 (aav A) :=
    (qEX A).of_le (by simp)
  have hsmooth := alH.comp_contMDiffOn hγ
  have hdist := Manifold.riemannianEDist_le_pathELength hsmooth
    (congrArg (aav A) hγ0) (congrArg (aav A) hγ1) zero_le_one
  have z7U := z7S g₀ A γ 0 1 hγ
  exact hdist.trans_lt (z7U.trans_lt uj)
theorem z7V (g₀ : k5) (r : ℝ)
    (x : cZ) (hx : x ∈ g₀.metric.ball 0 r)
    (y : cZ) (h : ‖y‖ = ‖x‖) : y ∈ g₀.metric.ball 0 r := by
  obtain ⟨A, hA⟩ := z7W x y h.symm
  have hdist := z7T g₀ A 0 x
  rw [z7R, hA] at hdist
  exact hdist.trans_lt hx
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aabP
    {M : Type u} [Qc M]
    [Qi (Qa ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} {H : avV g}
    (R : cIv g H) :
    (∃ kind : bay, ∃ Y : Set M,
      ∃ as9 azi : nJ g,
      ∃ C : aDp kind Y,
      ∃ hunion : Y = as9.carrier ∪ azi.carrier,
      ∃ hX : H.X ⊆ Y,
        R.region = .cRN kind as9 azi C hunion hX) ∨
    (∃ iG : cgx g,
      ∃ kind : bay,
      ∃ C : aDp kind iG.carrier,
      ∃ hX : H.X ⊆ iG.carrier,
        R.region = .cRO iG kind C hX) ∨
    (∃ cap : nJ g, ∃ hX : H.X ⊆ cap.carrier,
      R.region = .dCc cap hX) ∨
    (∃ iG : aKh g, ∃ hX : H.X ⊆ iG.carrier,
      R.region = .dRQ iG hX) ∨
    (∃ iG : auu g H.X,
      R.region = .iG iG) ∨
    (∃ fibration : bW5 g H.X,
      R.region = .fibration fibration) := by
  cases h : R.region with
  | cRN kind as9 azi C hunion hX =>
      exact Or.inl ⟨kind, _, as9, azi, C, hunion, hX, rfl⟩
  | cRO iG kind C hX =>
      exact Or.inr (Or.inl ⟨iG, kind, C, hX, rfl⟩)
  | dCc cap hX =>
      exact Or.inr (Or.inr (Or.inl ⟨cap, hX, rfl⟩))
  | dRQ iG hX =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨iG, hX, rfl⟩)))
  | iG iG =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨iG, rfl⟩))))
  | fibration fibration =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fibration, rfl⟩))))
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology
set_option maxHeartbeats 3000000 in
theorem dfv.mxD
    {N : Nat} {M : Type u} [Qc M]
    [Qi (Qa Real (Fin 3)) M]
    [Qk (𝓡 3) ∞ M]
    {e : C(M, Qa Real (Fin N))} {epsilon : NNReal}
    (G : dfv e epsilon) (p : M)
    (s : Finset (Qa Real (Fin N))) (hsK : s ∈ G.K.faces)
    (hsize : ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
      ‖x - e p‖ ≤ 6 * (N + 1 : Real) * G.h) :
    ((∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) ↔
      ∃ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
        bt8 (aP3 e p) (e p) x = 0) ∧
    ((∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) →
      let P := {x | bt8 (aP3 e p) (e p) x = 0}
      bt8 (aP3 e p) (e p)
        (ccI P (N - 2) s) = 0 ∧
      (∃ w : Qa Real (Fin N) → Real,
        (∀ v ∈ s, brC N (N - 4) /
          (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) ≤ w v) ∧
        (∑ v ∈ s, w v) = 1 ∧
        (∑ v ∈ s, w v • v) = ccI P (N - 2) s) ∧
      ‖ccI (Set.range e) (N - 2) s -
          ccI P (N - 2) s‖ ≤
        24 * (N + 1 : Real) ^ 2 * (epsilon : Real) * G.h /
          brC N (N - 4)) := by
  classical
  let E := Qa Real (Fin N)
  let T := aP3 e p
  let A := bt8 T (e p)
  let P : Set E := {x | A x = 0}
  let L : Real := N + 1
  let b : Real := brC N (N - 4)
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := by
    dsimp [b, brC, b2R, dWO]
    positivity
  have hdim : Module.finrank Real Tᗮ + 3 = N := by
    have h := T.finrank_add_finrank_orthogonal
    rw [show Module.finrank Real T = 3 from G.qA0 p,
      finrank_euclideanSpace_fin] at h
    omega
  have qjG : 0 < Module.finrank Real Tᗮ := by
    have hN := G.j8U
    omega
  have hk : Module.finrank Real Tᗮ + 1 = N - 2 := by omega
  have oQ : (epsilon : Real) * (1000 * L) ≤ b :=
    (le_div_iff₀ (by positivity : (0 : Real) < 1000 * L)).mp G.gyM
  have hh : 0 < G.h := G.h_pos
  have ha : 0 < b * G.h / 2 := by positivity
  have hD : 0 < 2 * L * G.h := by positivity
  have cQ : (epsilon : Real) * (6 * L * G.h) < b * G.h / 2 := by
    have hmul := mul_le_mul_of_nonneg_right oQ G.h_pos.le
    nlinarith [mul_pos hb G.h_pos]
  have mxy : b * G.h / 2 + (epsilon : Real) * (6 * L * G.h) ≤ b * G.h := by
    linarith
  have o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E),
        b * G.h / 2 + (epsilon : Real) * (6 * L * G.h) ≤ infDist x (Set.range e) := by
    intro t hts htc x hx
    have htne : t.Nonempty := by
      by_contra hn
      have ht := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [ht, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hx
    exact mxy.trans
      (G.gap t (G.K.down_closed hsK hts htne) (by omega) x hx).le
  have hdiam : diam (s : Set E) ≤ 2 * L * G.h :=
    (diam_mono (subset_convexHull Real (s : Set E))
      (s.finite_toSet.isCompact_convexHull Real).isBounded).trans (G.geometry s hsK).2.1
  have ate : (epsilon : Real) * (diam (s : Set E) / (b * G.h / 2)) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_one ha).mpr
    have hmul := mul_le_mul_of_nonneg_right oQ G.h_pos.le
    have hd := mul_le_mul_of_nonneg_left hdiam epsilon.coe_nonneg
    nlinarith [mul_pos hb G.h_pos]
  obtain ⟨g, hgs, hg0, bQy, ccH, bSN⟩ := G.charts p
  obtain ⟨hiff, aFM⟩ := mxz e G.injective p g
    G.rho (6 * L * G.h) (b * G.h / 2) epsilon hgs hg0 bQy ccH bSN
    s (G.K.nonempty_of_mem_faces hsK) ha G.bgR hsize o8 cQ ate
  refine ⟨hiff, ?_⟩
  intro nZ
  change A (ccI P (N - 2) s) = 0 ∧ _
  obtain ⟨_, _, zL, w, _, hsum, hval, hbound⟩ :=
    zY7 e G.injective p g G.rho
      (6 * L * G.h) (b * G.h / 2) (2 * L * G.h) epsilon
      hgs hg0 bQy ccH bSN s (G.K.nonempty_of_mem_faces hsK) ha hD
      G.bgR qjG hsize (G.geometry s hsK).2.1 o8 cQ ate nZ
  change ‖ccI (Set.range e) (Module.finrank Real Tᗮ + 1) s -
    ccI P (Module.finrank Real Tᗮ + 1) s‖ ≤ _ at zL
  change (∑ v ∈ s, w v • v) =
    ccI P (Module.finrank Real Tᗮ + 1) s at hval
  rw [hk] at zL hval
  have hFne : (dHh P (N - 2) s).Nonempty := by
    obtain ⟨v, hv⟩ := G.K.nonempty_of_mem_faces hsK
    obtain ⟨t, hts, _, htc, x0, hx0, ciy, _⟩ := aFM v hv nZ
    refine ⟨t, (efq P (N - 2) s t).mpr
      ⟨hts, ?_, x0, hx0, ciy⟩⟩
    change t.card = Module.finrank Real Tᗮ + 1 at htc
    exact htc.trans hk
  have hcenter : ccI P (N - 2) s ∈ P := by
    have zY8 : Convex Real P := (convex_singleton (0 : Tᗮ)).affine_preimage A
    unfold ccI
    apply zY8.centerMass_mem (fun _ _ => zero_le_one)
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hFne.card_pos
    · intro t ht
      exact (j8V P t
        ((efq P (N - 2) s t).mp ht).2.2).2
  refine ⟨hcenter, ⟨w, ?_, hsum, hval⟩, ?_⟩
  · intro v hv
    have hpow : (2 : Real) ^ s.card ≤ (2 : Real) ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) (G.geometry s hsK).1
    calc
      b / (4 * L * (2 : Real) ^ (N + 1)) ≤ b / (4 * L * (2 : Real) ^ s.card) :=
        div_le_div_of_nonneg_left hb.le (by positivity)
          (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = (b * G.h / 2) / ((2 * L * G.h) * (2 : Real) ^ s.card) := by
        field_simp [ne_of_gt hh, ne_of_gt hb, ne_of_gt hL]
        ring
      _ ≤ w v := hbound v hv
  · apply zL.trans_eq
    change (2 * L * G.h / (b * G.h / 2)) *
      ((epsilon : Real) * (6 * L * G.h)) = 24 * L ^ 2 * (epsilon : Real) * G.h / b
    field_simp [ne_of_gt hh, ne_of_gt hb, ne_of_gt hL]
    ring
end Poincare.Topology
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.Euler
universe u v
variable {M : Type u} [Qc M] [T2Space M]
  [Qi (Qa ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
  {I : Type v}
omit [T2Space M] in
theorem gpo (face : I → auq M)
    (coordinates : I → Qd (Qa ℝ (Fin 2)) M)
    (basis : I → Qj (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (fq : ∀ i k, ((face i).boundary k).map = coordinates i ∘
      adz (basis i (k.succAbove 0)) (basis i (k.succAbove 1))) (i : I) :
    Function.Injective (au9 face i) := by
  intro k l h
  apply adKb (coordinates i) (basis i) (hsource i)
  simpa only [fq] using (dkW face i i k l).mp h
omit [T2Space M] in
theorem adKo (face : I → auq M)
    (coordinates : I → Qd (Qa ℝ (Fin 2)) M)
    (basis : I → Qj (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (fq : ∀ i k, ((face i).boundary k).map = coordinates i ∘
      adz (basis i (k.succAbove 0)) (basis i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (i : I) (k : Fin 3) :
    ({(bx8 face coordinates basis (au9 face i k)).1,
      (bx8 face coordinates basis (au9 face i k)).2} :
      Set (ali coordinates basis)) =
    {crz coordinates basis i (k.succAbove 0),
      crz coordinates basis i (k.succAbove 1)} := by
  let e := au9 face i k
  have hpair := adKc (coordinates i) (basis i)
    (hsource i) k (btd face e) (hinj e.out.1 e.out.2)
    (by dsimp only [e]; rw [jw3, fq])
  apply (Set.image_injective.mpr
    (Subtype.val_injective : Function.Injective (Subtype.val : ali coordinates basis → M)))
  simp only [Set.image_insert_eq, Set.image_singleton]
  simpa [bx8, crz, btd, fq,
    adz, e] using hpair
theorem kQZ [Finite I] (face : I → auq M)
    (coordinates : I → Qd (Qa ℝ (Fin 2)) M)
    (basis : I → Qj (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (o7 : ∀ i, (face i).carrier = coordinates i '' convexHull ℝ (range (basis i)))
    (fq : ∀ i k, ((face i).boundary k).map = coordinates i ∘
      adz (basis i (k.succAbove 0)) (basis i (k.succAbove 1)))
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
    ∃ adjacent : aSA face → I × I,
      (∀ e, (adjacent e).1 ≠ (adjacent e).2) ∧
      ∀ e i, (∃ k, au9 face i k = e) ↔
        i = (adjacent e).1 ∨ i = (adjacent e).2 := by
  classical
  have nZ (e d : aSA face) (hed : e ≠ d) :
      (btd face e).map '' Icc (0 : ℝ) 1 ∩
        (btd face d).map '' Icc (0 : ℝ) 1 ⊆
      {(btd face e).map 0, (btd face e).map 1} := by
    apply iaj face coordinates basis hsource fq hinj hinter
      e.out.1 d.out.1 e.out.2 d.out.2
    intro heq
    apply hed
    have h := (dkW face e.out.1 d.out.1 e.out.2 d.out.2).mpr heq
    exact (Quotient.out_eq e).symm.trans (h.trans (Quotient.out_eq d))
  choose left right aDj aJE using fun e =>
    adKr
      (i8z face) (btd face) (au9 face)
      (adKs face)
      (fun e => ⟨e.out.1, e.out.2, Quotient.out_eq e⟩)
      (fun e => hinj e.out.1 e.out.2) nZ
      coordinates basis hsource o7 cW hcover e
  exact ⟨fun e => (left e, right e), aDj, aJE⟩
end PoincareMT.Topology.Surface.Euler
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
def ghy (a b e : ℝ) : Set (Qa ℝ (Fin 2)) :=
  m8 ⁻¹' ball (a, b) e
def d1q (a b e : ℝ) : Set (Qa ℝ (Fin 2)) :=
  m8 ⁻¹' closedBall (a, b) e
theorem adLi (a b e : ℝ) :
    ghy a b e =
      {z | z 0 ∈ Ioo (a - e) (a + e) ∧ z 1 ∈ Ioo (b - e) (b + e)} := by
  ext z
  simp only [ghy, ← ball_prod_same, mem_preimage, mem_prod,
    i8B, Real.ball_eq_Ioo, mem_ofPred_eq]
theorem adLj (a b e : ℝ) :
    d1q a b e =
      {z | z 0 ∈ Icc (a - e) (a + e) ∧ z 1 ∈ Icc (b - e) (b + e)} := by
  ext z
  simp only [d1q, ← closedBall_prod_same, mem_preimage, mem_prod,
    i8B, Real.closedBall_eq_Icc, mem_ofPred_eq]
theorem kzQ (a b e : ℝ) :
    ghy a b e ⊆ d1q a b e :=
  preimage_mono ball_subset_closedBall
theorem r2q (a b e : ℝ) :
    IsOpen (ghy a b e) :=
  isOpen_ball.preimage m8.continuous
universe u
variable {M : Type u} [Qc M]
  [Qi (Qa ℝ (Fin 2)) M]
structure g2u (x y : M) (rx ry : ℝ) (p : M) where
  coordinates : Qd (Qa ℝ (Fin 2)) M
  width : ℝ
  anr : 0 < width
  bTh : p ∈ coordinates.target
  bfG : coordinates.symm p = m8.symm (ry ^ 2, rx ^ 2)
  cKm : coordinates.target ⊆
    (chartAt (Qa ℝ (Fin 2)) x).source ∩
      (chartAt (Qa ℝ (Fin 2)) y).source
  smooth : Qf (𝓡 2) (𝓡 2) ∞ coordinates coordinates.source
  ce9 : Qf (𝓡 2) (𝓡 2) ∞ coordinates.symm coordinates.target
  rectangle_subset : d1q (ry ^ 2) (rx ^ 2) width ⊆ coordinates.source
  nw9 : ∀ z ∈ coordinates.source,
    ‖chartAt (Qa ℝ (Fin 2)) y (coordinates z) -
      chartAt (Qa ℝ (Fin 2)) y y‖ ^ 2 = z 0 ∧
    ‖chartAt (Qa ℝ (Fin 2)) x (coordinates z) -
      chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 = z 1
  r2u : ∀ z ∈ coordinates.source, coordinates z ∈ ar0 y ry ↔ z 0 = ry ^ 2
  r2t : ∀ z ∈ coordinates.source, coordinates z ∈ ar0 x rx ↔ z 1 = rx ^ 2
namespace g2u
variable {x y p : M} {rx ry : ℝ} (P : g2u x y rx ry p)
def bcU : Set M :=
  P.coordinates '' ghy (ry ^ 2) (rx ^ 2) P.width
def carrier : Set M :=
  P.coordinates '' d1q (ry ^ 2) (rx ^ 2) P.width
theorem dK7 : P.bcU ⊆ P.carrier :=
  image_mono (kzQ _ _ _)
theorem ghz : IsOpen P.bcU :=
  P.coordinates.isOpen_image_of_subset_source (r2q _ _ _)
    ((kzQ _ _ _).trans P.rectangle_subset)
theorem eld : p ∈ P.bcU := by
  refine ⟨P.coordinates.symm p, ?_, P.coordinates.right_inv P.bTh⟩
  rw [P.bfG]
  change m8 (m8.symm (ry ^ 2, rx ^ 2)) ∈
    ball (ry ^ 2, rx ^ 2) P.width
  rw [m8.apply_symm_apply]
  exact mem_ball_self P.anr
theorem dys : P.carrier ⊆ P.coordinates.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact P.coordinates.map_source (P.rectangle_subset hz)
end g2u
variable [Qk (𝓡 2) ∞ M]
theorem adLa (x y : M) {rx ry : ℝ}
    (hrx : 0 < rx) (hry : 0 < ry)
    (c6h : closedBall (chartAt (Qa ℝ (Fin 2)) x x) rx ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    (cE7 : closedBall (chartAt (Qa ℝ (Fin 2)) y y) ry ⊆
      (chartAt (Qa ℝ (Fin 2)) y).target)
    {p : M} (hpx : p ∈ ar0 x rx) (hpy : p ∈ ar0 y ry)
    (l7 : cjO x rx y ry)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ P : g2u x y rx ry p, P.carrier ⊆ N := by
  obtain ⟨C, hpC, htarget, hC, aHi, hcenter, aao, hcy, hcx⟩ :=
    adK2 x y hrx hry c6h cE7 hpx hpy l7
  let c := m8.symm (ry ^ 2, rx ^ 2)
  have hc : c ∈ C.source := by
    change m8.symm (ry ^ 2, rx ^ 2) ∈ C.source
    rw [← hcenter]
    exact C.map_target hpC
  have hCc : C c = p := by
    change C (m8.symm (ry ^ 2, rx ^ 2)) = p
    rw [← hcenter]
    exact C.right_inv hpC
  have hsource : C.source ∩ C ⁻¹' N ∈ 𝓝 c :=
    Filter.inter_mem (C.open_source.mem_nhds hc)
      ((C.continuousAt hc).preimage_mem_nhds (hCc.symm ▸ hN))
  have ad7 : m8.symm ⁻¹' (C.source ∩ C ⁻¹' N) ∈
      𝓝 (ry ^ 2, rx ^ 2) :=
    m8.symm.continuous.continuousAt.preimage_mem_nhds hsource
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp ad7
  have bOP : d1q (ry ^ 2) (rx ^ 2) (δ / 2) ⊆
      C.source ∩ C ⁻¹' N := by
    intro z hz
    have hz' : m8 z ∈ ball (ry ^ 2, rx ^ 2) δ :=
      closedBall_subset_ball (half_lt_self hδ) hz
    have h := bxD hz'
    change m8.symm (m8 z) ∈ C.source ∩ C ⁻¹' N at h
    simpa only [m8.symm_apply_apply] using h
  let P : g2u x y rx ry p := {
    coordinates := C
    width := δ / 2
    anr := half_pos hδ
    bTh := hpC
    bfG := hcenter
    cKm := htarget
    smooth := hC
    ce9 := aHi
    rectangle_subset := fun _ hz => (bOP hz).1
    nw9 := aao
    r2u := hcy
    r2t := hcx }
  refine ⟨P, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (bOP hz).2
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qi (Qa ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
omit [T2Space M] in
theorem aVx.gvM
    (e : aVx M) (p : M)
    (hinj : InjOn e.map (Icc (0 : ℝ) 1))
    (lC : e.map '' Icc (0 : ℝ) 1 ⊆ (chartAt (Qa ℝ (Fin 2)) p).source)
    (aG1 : interior (e.map '' Icc (0 : ℝ) 1) = ∅)
    {A B N : Set M} {t : ℝ}
    (hA : IsClosed A) (hB : IsClosed B)
    (iA9 : closure (interior A) = A) (exZ : closure (interior B) = B)
    (hdisjoint : Disjoint (interior A) (interior B))
    (ht : t ∈ Ioo (0 : ℝ) 1) (htA : e.map t ∈ A) (htB : e.map t ∈ B)
    (hN : N ∈ 𝓝 (e.map t))
    (bkB : N ∩ frontier A ⊆ e.map '' Icc (0 : ℝ) 1)
    (a6D : N ∩ frontier B ⊆ e.map '' Icc (0 : ℝ) 1) :
    e.map t ∈ interior (A ∪ B) := by
  obtain ⟨W, U, V, amu, htW, hWsub, _, _, hU, hV, _, asY, _⟩ :=
    e.nw6 p hinj lC ht hN
  have hdense : Dense (e.map '' Icc (0 : ℝ) 1)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp aG1
  have fLJ : W ⊆ closure (U ∪ V) := by
    rw [← asY]
    intro q hq
    apply mem_closure_iff.mpr
    intro O hO hqO
    obtain ⟨z, ⟨hzO, hzW⟩, hzK⟩ :=
      hdense.inter_open_nonempty (O ∩ W) (hO.inter amu) ⟨q, hqO, hq⟩
    exact ⟨z, hzO, hzW, hzK⟩
  have hcover := Poincare.Topology.lgX
    hA hB iA9 exZ hdisjoint htA htB (amu.mem_nhds htW)
    asY hU.isConnected.isPreconnected hV.isConnected.isPreconnected
    hU.nonempty hV.nonempty fLJ
    (fun _ hq => bkB ⟨hWsub hq.1, hq.2⟩)
    (fun _ hq => a6D ⟨hWsub hq.1, hq.2⟩)
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (amu.mem_nhds htW) hcover)
namespace ajc
variable {F : Qd (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem cPj : closure (interior B.carrier) = B.carrier := by
  apply subset_antisymm (closure_minimal interior_subset B.aoL)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let H : ℝ × ℝ → Qa ℝ (Fin 2) :=
    fun q => m8.symm (q.1, q.2 * B.height q.1)
  have hclosure : closure S = T := by
    simp only [S, T, closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hH : ContinuousOn H T := m8.symm.continuous.continuousOn.comp
    (continuousOn_fst.prodMk (continuousOn_snd.mul
      (B.erF.comp continuousOn_fst (fun _ hq => hq.1)))) (fun _ _ => mem_univ _)
  have hHT : MapsTo H T B.rE := by
    intro q hq
    rw [B.a7A]
    simp only [H, mem_ofPred_eq, m8.apply_symm_apply]
    exact ⟨hq.1, mul_nonneg hq.2.1 (B.height_pos hq.1).le,
      (mul_le_mul_of_nonneg_right hq.2.2 (B.height_pos hq.1).le).trans_eq (one_mul _)⟩
  have hHS : MapsTo H S B.bZa := by
    intro q hq
    have ht : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq.1
    exact ⟨hq.1, mul_pos hq.2.1 (B.height_pos ht),
      (mul_lt_mul_of_pos_right hq.2.2 (B.height_pos ht)).trans_eq (one_mul _)⟩
  have hmap : ContinuousOn (B.coordinates ∘ H) T :=
    B.coordinates.continuousOn.comp hH (fun _ hq => B.a2C (hHT hq))
  have cLN : (B.coordinates ∘ H) '' S ⊆ interior B.carrier := by
    rintro z ⟨q, hq, rfl⟩
    exact B.nxg ⟨H q, hHS hq, rfl⟩
  intro z hz
  rw [B.bOw] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  have hq' := hq
  rw [B.a7A] at hq'
  let w : ℝ × ℝ := ((m8 q).1,
    (m8 q).2 / B.height (m8 q).1)
  have hw : w ∈ T := ⟨hq'.1,
    div_nonneg hq'.2.1 (B.height_pos hq'.1).le,
    (div_le_one (B.height_pos hq'.1)).mpr hq'.2.2⟩
  have hHw : H w = q := by
    change m8.symm ((m8 q).1,
      (m8 q).2 / B.height (m8 q).1 *
        B.height (m8 q).1) = q
    rw [div_mul_cancel₀ _ (B.height_pos hq'.1).ne']
    exact m8.symm_apply_apply q
  have hz : B.coordinates q ∈ (B.coordinates ∘ H) '' closure S :=
    ⟨w, hclosure.symm ▸ hw, by simp only [Function.comp_apply, hHw]⟩
  exact closure_mono cLN ((hclosure ▸ hmap).image_closure hz)
noncomputable def ajE (right : Bool) : aVx M :=
  if right then (B.pair B.agp).lower.boundary 0
  else (B.pair B.agr).upper.boundary 2
private def endpoint (right : Bool) : ℝ := if right then 1 else 0
private theorem fgx (right : Bool) : endpoint right ∈ Icc (0 : ℝ) 1 := by
  cases right <;> simp [endpoint]
omit [T2Space M] in
theorem bSf (right : Bool) (t : ℝ) :
    (B.ajE right).map t = B.coordinates
      (m8.symm (endpoint right, t * B.height (endpoint right))) := by
  cases right
  · change ((B.pair B.agr).upper.boundary 2).map t = _
    rw [(B.pair B.agr).left_edge]
    have fO : B.agr.castSucc = 0 := rfl
    have hh := (B.a1s B.agr).1
    rw [fO, B.aJ7, B.interface.dyB] at hh
    change B.coordinates (m8.symm
      (B.cut B.agr.castSucc, 0 + t * (B.aur B.agr
        (B.cut B.agr.castSucc) - 0))) = _
    simp only [fO, B.aJ7, hh, endpoint, Bool.false_eq_true, ↓reduceIte,
      B.c8p, sub_zero, zero_add]
  · change ((B.pair B.agp).lower.boundary 0).map t = _
    rw [(B.pair B.agp).right_edge]
    have hlast : B.agp.succ = Fin.last B.interface.count := by
      apply Fin.ext
      dsimp [agp]
      have hn := B.interface.count_pos
      omega
    have hh := (B.a1s B.agp).2
    rw [hlast, B.aId, B.interface.cGM] at hh
    change B.coordinates (m8.symm
      (B.cut B.agp.succ, 0 + t * (B.aur B.agp
        (B.cut B.agp.succ) - 0))) = _
    simp only [hlast, B.aId, hh, endpoint, ↓reduceIte,
      B.crF, sub_zero, zero_add]
omit [T2Space M] in
private theorem r29 {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) (B.height x)) :
    m8.symm (x, z) ∈ B.rE := by
  rw [B.a7A]
  simpa only [mem_ofPred_eq, m8.apply_symm_apply, mem_Icc] using And.intro hx hz
omit [T2Space M] in
private theorem kz2 (right : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m8.symm (endpoint right, t * B.height (endpoint right)) ∈ B.rE :=
  B.r29 (fgx right)
    ⟨mul_nonneg ht.1 (B.height_pos (fgx right)).le,
      (mul_le_mul_of_nonneg_right ht.2 (B.height_pos (fgx right)).le).trans_eq (one_mul _)⟩
omit [T2Space M] in
theorem jxt (right : Bool) :
    InjOn (B.ajE right).map (Icc (0 : ℝ) 1) := by
  intro t ht s hs heq
  rw [B.bSf, B.bSf] at heq
  have hq := B.coordinates.injOn (B.a2C (B.kz2 right ht))
    (B.a2C (B.kz2 right hs)) heq
  have hm := congrArg (fun q => (m8 q).2) hq
  simp only [m8.apply_symm_apply] at hm
  exact (mul_left_inj' (B.height_pos (fgx right)).ne').mp hm
omit [T2Space M] in
theorem aVu (right : Bool) :
    (B.ajE right).map '' Icc (0 : ℝ) 1 =
      if right then B.ajW else B.akV := by
  cases right
  · exact B.fbO
  · exact B.ffy
omit [T2Space M] in
theorem cPt (right : Bool) :
    (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ frontier B.carrier := by
  rw [B.aVu]
  cases right
  · exact fun _ h => B.b9t (Or.inl (Or.inr h))
  · exact fun _ h => B.b9t (Or.inr h)
omit [T2Space M] in
theorem adMb : IsCompact B.akz := by
  rw [akz, ← B.adMa]
  exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    ((B.pair i).lower.boundary 2).smooth.continuousOn
omit [T2Space M] in
theorem eNT : IsCompact B.bqG := by
  apply isCompact_iUnion
  intro i
  rw [← B.jyt]
  exact isCompact_Icc.image_of_continuousOn ((B.pair i).upper.boundary 0).smooth.continuousOn
omit [T2Space M] in
private theorem adMc :
    (fun t => B.coordinates (m8.symm (t, 0))) '' Icc (0 : ℝ) 1 =
      B.akz := by
  have hab : a ≤ b := by
    simpa only [B.cuts.A_zero, B.cuts.cGR] using (B.cuts.separated 0
      ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩).le
  have hi : (fun t : ℝ => a + t * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
    simpa using
      ((continuous_const : Continuous (fun _ : ℝ => a)).add
        (continuous_id.mul_const (b - a))).continuousOn.image_Icc_of_monotoneOn
        (zero_le_one : (0 : ℝ) ≤ 1) (fun x _ y _ hxy =>
          add_le_add_right (mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hab)) a)
  rw [akz, ← hi, image_image]
  exact image_congr (fun t _ => B.fbM t)
omit [T2Space M] in
private theorem adMd (right : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (B.ajE right).map t ∉ B.akz ∪ B.bqG ∪
      ((B.ajE (!right)).map '' Icc (0 : ℝ) 1) := by
  have hsource := B.a2C (B.kz2 right (Ioo_subset_Icc_self ht))
  have jU {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
      (hz : z ∈ Icc (0 : ℝ) (B.height x))
      (heq : B.coordinates (m8.symm (x, z)) = (B.ajE right).map t) :
      x = endpoint right ∧ z = t * B.height (endpoint right) := by
    rw [B.bSf] at heq
    have hq := B.coordinates.injOn (B.a2C (B.r29 hx hz))
      hsource heq
    have hpair := congrArg m8 hq
    simp only [m8.apply_symm_apply, Prod.mk.injEq] at hpair
    exact hpair
  rintro ((jG | j4) | abZ)
  · rw [← B.adMc] at jG
    obtain ⟨x, hx, heq⟩ := jG
    have h := (jU hx ⟨le_rfl, (B.height_pos hx).le⟩ heq).2
    exact (mul_pos ht.1 (B.height_pos (fgx right))).ne h
  · rw [← B.dNJ] at j4
    obtain ⟨x, hx, heq⟩ := j4
    obtain ⟨arW, hz⟩ := jU hx ⟨(B.height_pos hx).le, le_rfl⟩ heq
    rw [arW] at hz
    have hlt := mul_lt_mul_of_pos_right ht.2 (B.height_pos (fgx right))
    rw [one_mul, ← hz] at hlt
    exact hlt.false
  · obtain ⟨s, hs, heq⟩ := abZ
    rw [B.bSf] at heq
    have sW := B.kz2 (!right) hs
    have hq := B.coordinates.injOn (B.a2C sW) hsource
      (heq.trans (B.bSf right t))
    have hx := congrArg (fun q => (m8 q).1) hq
    cases right <;> norm_num [endpoint] at hx
theorem jyn (right : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ N : Set M, IsOpen N ∧ (B.ajE right).map t ∈ N ∧
      N ∩ frontier B.carrier ⊆ (B.ajE right).map '' Icc (0 : ℝ) 1 := by
  let K := B.akz ∪ B.bqG ∪
    ((B.ajE (!right)).map '' Icc (0 : ℝ) 1)
  have hK : IsCompact K := (B.adMb.union B.eNT).union
    (isCompact_Icc.image_of_continuousOn (B.ajE (!right)).smooth.continuousOn)
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, B.adMd right ht, ?_⟩
  rintro q ⟨hq, cW⟩
  rw [B.fF2] at cW
  rw [B.aVu]
  have hnot := hq
  change q ∉ B.akz ∪ B.bqG ∪
    ((B.ajE (!right)).map '' Icc (0 : ℝ) 1) at hnot
  rw [B.aVu] at hnot
  cases right <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, mem_union] at hnot cW ⊢ <;> tauto
theorem adMe (right : Bool) :
    interior ((B.ajE right).map '' Icc (0 : ℝ) 1) = ∅ := by
  apply subset_empty_iff.mp
  rw [← interior_frontier B.aoL]
  exact interior_mono (B.cPt right)
theorem adMf (right : Bool) :
    ∃ p : M, (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source := by
  cases right
  · refine ⟨(B.pair B.agr).upper.chart, ?_⟩
    exact ((B.pair B.agr).upper.aPE 2).trans
      ((B.pair B.agr).upper.aoL.frontier_subset.trans
        (B.pair B.agr).upper.cGO)
  · refine ⟨(B.pair B.agp).lower.chart, ?_⟩
    exact ((B.pair B.agp).lower.aPE 0).trans
      ((B.pair B.agp).lower.aoL.frontier_subset.trans
        (B.pair B.agp).lower.cGO)
variable {F' : Qd (Qa ℝ (Fin 2)) M}
  {lo' : ℝ → ℝ} {a' b' ua' wa' ub' wb' ra' rb' : ℝ}
  (B' : ajc F' lo' a' b' ua' wa' ub' wb' ra' rb')
theorem adMg (right right' : Bool)
    {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpoint : (B.ajE right).map t = (B'.ajE right').map s)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 =
      (B'.ajE right').map '' Icc (0 : ℝ) 1)
    (hinter : B.carrier ∩ B'.carrier ⊆ frontier B.carrier) :
    (B.ajE right).map t ∈ interior (B.carrier ∪ B'.carrier) := by
  obtain ⟨N, hN, htN, aXc⟩ := B.jyn right ht
  obtain ⟨N', hN', ey3, adMh⟩ := B'.jyn right' hs
  obtain ⟨p, lC⟩ := B.adMf right
  have hdisjoint : Disjoint (interior B.carrier) (interior B'.carrier) := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact disjoint_left.mp disjoint_interior_frontier hq
      (hinter ⟨interior_subset hq, interior_subset hq'⟩)
  apply (B.ajE right).gvM p
    (B.jxt right) lC (B.adMe right)
    B.aoL B'.aoL B.cPj B'.cPj
    hdisjoint ht
    (B.aoL.frontier_subset (B.cPt right
      ⟨t, Ioo_subset_Icc_self ht, rfl⟩))
    (hpoint ▸ B'.aoL.frontier_subset (B'.cPt right'
      ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
    ((hN.inter hN').mem_nhds ⟨htN, hpoint ▸ ey3⟩)
  · exact fun _ hq => aXc ⟨hq.1.1, hq.2⟩
  · intro q hq
    rw [aLO]
    exact adMh ⟨hq.1.2, hq.2⟩
theorem jyq (right right' : Bool)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 =
      (B'.ajE right').map '' Icc (0 : ℝ) 1)
    (hinter : B.carrier ∩ B'.carrier ⊆ frontier B.carrier) :
    ((B.ajE right).map '' Ioo (0 : ℝ) 1) ∩
      ((B'.ajE right').map '' Ioo (0 : ℝ) 1) ⊆
        interior (B.carrier ∪ B'.carrier) := by
  rintro q ⟨⟨t, ht, rfl⟩, s, hs, heq⟩
  exact B.adMg B' right right' ht hs heq.symm aLO hinter
end ajc
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qi (Qa ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
namespace bCf
variable {F : Qd (Qa ℝ (Fin 2)) M}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
omit [T2Space M] in
theorem adLT {z : M} (hz : z ∈ B.lower.carrier)
    (htop : (m8 (F.symm z)).2 =
      hi (m8 (F.symm z)).1) :
    z = F (m8.symm (b, hi b)) := by
  rw [B.lower.bOw] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [B.nxh] at hw
  have afm : w 0 ∈ Icc a b ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
    change w ∈ {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1}
    rw [← dNS hab zero_lt_one]
    exact Or.inl hw
  have sW : m8.symm (a5k lo hi (m8 w)) ∈
      dNU lo hi a b := by
    change m8
      (m8.symm (a5k lo hi (m8 w))) ∈
      {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
    rw [m8.apply_symm_apply, ← i8p B.gap]
    exact ⟨m8 w, afm, rfl⟩
  rw [B.fAm, F.left_inv (B.a2C sW),
    m8.apply_symm_apply] at htop
  change lo (w 0) + w 1 * (hi (w 0) - lo (w 0)) = hi (w 0) at htop
  have hy : w 1 = 1 := by nlinarith [B.gap (w 0) afm.1]
  have jU := (fGm hab zero_lt_one w).mp hw
  simp only [sub_zero, div_one, hy] at jU
  have hx : w 0 = b := by
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mp jU.2.1
    linarith [afm.1.2]
  rw [B.fAm]
  apply congrArg F
  apply congrArg m8.symm
  change (w 0, lo (w 0) + w 1 * (hi (w 0) - lo (w 0))) = (b, hi b)
  simp [hx, hy]
omit [T2Space M] in
theorem r2Z :
    (B.upper.boundary 0).map '' Icc (0 : ℝ) 1 =
      (fun t => F (m8.symm (t, hi t))) '' Icc a b := by
  have ahM : (fun t : ℝ => a + t * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
    have hc : Continuous (fun t : ℝ => a + t * (b - a)) := by fun_prop
    simpa using hc.continuousOn.image_Icc_of_monotoneOn
      (zero_le_one : (0 : ℝ) ≤ 1) (fun x _ y _ hxy => by nlinarith)
  rw [← ahM, image_image]
  exact image_congr (fun t _ => B.kzY t)
end bCf
namespace ajc
variable {F : Qd (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem ghF (f : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) :
    f x = x * f.linear 1 + f 0 := by
  have hlin : f.linear x = x * f.linear 1 := by
    simpa using f.linear.map_smul x (1 : ℝ)
  simpa only [Pi.add_apply, hlin] using congrFun f.decomp x
private theorem adLU (f : ℝ →ᵃ[ℝ] ℝ)
    {c d x y : ℝ} (hcd : c ≠ d) (hy : y ≠ f x) :
    Qh ℝ (![(c, f c), (d, f d), (x, y)] : Fin 3 → ℝ × ℝ) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum j
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  have hx := congrArg Prod.fst hsum
  have hy' := congrArg Prod.snd hsum
  simp [Fin.sum_univ_succ] at hw hx hy'
  have hnormal : w 2 * (y - f x) = 0 := by
    rw [ghF f c, ghF f d] at hy'
    rw [ghF f x]
    nlinarith [congrArg (fun r : ℝ => r * f.linear 1) hx,
      congrArg (fun r : ℝ => r * f 0) hw]
  have hw2 : w 2 = 0 := (mul_eq_zero.mp hnormal).resolve_right (sub_ne_zero.mpr hy)
  rw [hw2, zero_mul, add_zero] at hx
  rw [hw2, add_zero] at hw
  have hw1 : w 1 = 0 := by
    have hm : w 1 * (d - c) = 0 := by
      nlinarith [congrArg (fun r : ℝ => r * c) hw]
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hcd.symm)
  fin_cases j <;> simp_all
omit [T2Space M] in
theorem n3z :
    B.interface.piece B.agr a ≠ lo a := by
  let Q := B.interface
  let i := B.agr
  have hi : i.castSucc = 0 := rfl
  have hcell : Q.cut 0 ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ) := by
    rw [hi]
    exact ⟨le_rfl, by simpa only [hi] using
      (Q.aof           (Fin.castSucc_lt_succ (i := i))).le⟩
  have hdom := Q.gpS i hcell
  have hc : Q.cut 0 = a + ra * ua := Q.aJ7
  have hv : Q.piece i (Q.cut 0) = lo a + ra * wa := by
    have h := (Q.ce8 i).1
    rw [hi] at h
    exact h.trans (congrArg Prod.snd Q.hv7)
  intro hbad
  change Q.piece i a = lo a at hbad
  have hua : ua ≠ 0 := by
    intro hu
    have hca : Q.cut 0 = a := by simpa only [hu, mul_zero, add_zero] using hc
    have h := (Q.ce8 i).1
    rw [hi, hca, hbad] at h
    linarith [(Q.cGQ 0).1]
  have hslope : ua * (Q.piece i).linear 1 = wa := by
    have heval := ghF (Q.piece i) (Q.cut 0)
    have ha := ghF (Q.piece i) a
    rw [hv, hc] at heval
    rw [hbad] at ha
    have hm : ra * (ua * (Q.piece i).linear 1 - wa) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left B.dNY.ne')
  have w8 (t : ℝ) : Q.piece i (a + t * ua) = lo a + t * wa := by
    have hm := congrArg (fun r : ℝ => t * r) hslope
    nlinarith [ghF (Q.piece i) (a + t * ua),
      ghF (Q.piece i) a]
  have hzero : (fun t : ℝ => Q.projection i (a + t * ua)) =ᶠ[𝓝 ra] fun _ => 0 := by
    filter_upwards [B.cuts.left.parameter.open_source.mem_nhds Q.ce3] with t ht
    dsimp only [fbJ.projection]
    rw [w8]
    have hh : lo a + t * wa - lo (a + t * ua) = B.cuts.left.parameter t :=
      (B.cuts.left.map_eq t).symm
    rw [hh]
    unfold eoW
    have hA : B.cuts.A (B.cuts.left.parameter t) = a + t * ua :=
      B.cuts.left.c8C ht
    rw [hA]
    simp
  have hd : HasDerivAt (Q.projection i) (deriv (Q.projection i) (Q.cut 0)) (a + ra * ua) := by
    rw [← hc]
    exact (((Q.c8A B.ajT i) _ hdom).contDiffAt
      ((Q.kRM B.acq B.ajT i).mem_nhds hdom)).differentiableAt
        (by simp) |>.hasDerivAt
  have hcomp := hd.comp ra (((hasDerivAt_id ra).mul_const ua).const_add a)
  have heq : deriv (Q.projection i) (Q.cut 0) * ua = 0 := by
    simpa only [one_mul] using
      hcomp.unique ((hasDerivAt_const ra (0 : ℝ)).congr_of_eventuallyEq hzero)
  exact (mul_ne_zero (Q.jmm B.acq B.ajT i hcell).ne' hua) heq
omit [T2Space M] in
theorem adLV :
    Qh ℝ (fun j : Fin 3 => m8.symm
      (![(B.interface.cut 0, B.interface.piece B.agr (B.interface.cut 0)),
        (B.interface.cut B.agr.succ,
          B.interface.piece B.agr (B.interface.cut B.agr.succ)),
        (a, lo a)] j)) := by
  have hcd : B.interface.cut 0 ≠ B.interface.cut B.agr.succ :=
    (B.interface.aof (Fin.castSucc_lt_succ (i := B.agr))).ne
  exact (adLU (B.interface.piece B.agr) hcd
    B.n3z.symm).map'
      m8.symm.toContinuousLinearMap.toLinearMap.toAffineMap
      m8.symm.injective
noncomputable def bCg :
    Qj (Fin 3) ℝ (Qa ℝ (Fin 2)) :=
  Poincare.Topology.Plane.anf.a9Z
    (fun j : Fin 3 => m8.symm
      (![(B.interface.cut 0, B.interface.piece B.agr (B.interface.cut 0)),
        (B.interface.cut B.agr.succ,
          B.interface.piece B.agr (B.interface.cut B.agr.succ)),
        (a, lo a)] j)) B.adLV
omit [T2Space M] in
theorem hwX : B.bCg 0 =
    m8.symm
      (B.interface.cut 0, lo (B.interface.cut 0) + B.interface.height 0) := by
  change m8.symm
      (B.interface.cut 0, B.interface.piece B.agr (B.interface.cut 0)) = _
  have h := (B.interface.ce8 B.agr).1
  have fO : B.agr.castSucc = 0 := rfl
  rw [fO] at h
  rw [h]
omit [T2Space M] in
theorem r20 : B.bCg 1 =
    m8.symm (B.interface.cut B.agr.succ,
      lo (B.interface.cut B.agr.succ) + B.interface.height B.agr.succ) := by
  change m8.symm (B.interface.cut B.agr.succ,
      B.interface.piece B.agr (B.interface.cut B.agr.succ)) = _
  rw [(B.interface.ce8 B.agr).2]
omit [T2Space M] in
@[simp] theorem r21 :
    B.bCg 2 = m8.symm (a, lo a) := rfl
omit [T2Space M] in
theorem lg2 :
    ((B.pair B.agr).upper.boundary 0).map '' Icc (0 : ℝ) 1 =
      F '' segment ℝ (B.bCg 0) (B.bCg 1) := by
  rw [B.jyt, B.hwX, B.r20]
  have aj7 := image_segment ℝ
    m8.symm.toContinuousLinearMap.toLinearMap.toAffineMap
    (B.interface.cut 0, lo (B.interface.cut 0) + B.interface.height 0)
    (B.interface.cut B.agr.succ,
      lo (B.interface.cut B.agr.succ) + B.interface.height B.agr.succ)
  simpa [image_image, LinearMap.toAffineMap, agr] using congrArg (fun S => F '' S) aj7
omit [T2Space M] in
theorem lg3 :
    B.akV = F '' segment ℝ (B.bCg 0) (B.bCg 2) := by
  rw [B.hwX, B.r21, B.interface.hv7]
  unfold akV
  have aj7 := image_segment ℝ
    m8.symm.toContinuousLinearMap.toLinearMap.toAffineMap
    (a + ra * ua, lo a + ra * wa) (a, lo a)
  rw [segment_symm ℝ (a, lo a) (a + ra * ua, lo a + ra * wa)]
  simpa [image_image, LinearMap.toAffineMap] using congrArg (fun S => F '' S) aj7
omit [T2Space M] in
private theorem r22 {q : Qa ℝ (Fin 2)}
    (hq : q ∈ B.rE) (hout : B.coordinates q ∉ interior B.carrier) :
    (m8 q).1 = 0 ∨ (m8 q).1 = 1 ∨
      (m8 q).2 = 0 ∨
      (m8 q).2 = B.height (m8 q).1 := by
  have h := hq
  rw [B.a7A] at h
  by_contra! hn
  exact hout (B.nxg ⟨q,
    ⟨⟨lt_of_le_of_ne h.1.1 hn.1.symm, lt_of_le_of_ne h.1.2 hn.2.1⟩,
      lt_of_le_of_ne h.2.1 hn.2.2.1.symm,
      lt_of_le_of_ne h.2.2 hn.2.2.2⟩, rfl⟩)
omit [T2Space M] in
private theorem kzZ {i : Fin B.interface.count}
    (ht : (0 : ℝ) ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) : i = B.agr := by
  have hz : B.cut i.castSucc = B.cut 0 := by
    rw [B.aJ7]
    exact le_antisymm ht.1 (by simpa using B.aof.monotone (Fin.zero_le i.castSucc))
  have hi := congrArg Fin.val (B.aof.injective hz)
  exact Fin.ext hi
omit [T2Space M] in
private theorem nxi {i : Fin B.interface.count}
    (ht : (1 : ℝ) ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) : i = B.agp := by
  have ho : B.cut i.succ = B.cut (Fin.last B.interface.count) := by
    rw [B.aId]
    exact le_antisymm (by simpa using B.aof.monotone (Fin.le_last i.succ)) ht.2
  have hi := congrArg Fin.val (B.aof.injective ho)
  apply Fin.ext
  dsimp [agp]
  simp only [Fin.val_succ, Fin.val_last] at hi
  omega
omit [T2Space M] in
private theorem nxj {q : Qa ℝ (Fin 2)}
    (hq : q ∈ B.rE) (hz : (m8 q).2 = 0) :
    B.coordinates q ∈ B.akz := by
  have h := hq
  rw [B.a7A] at h
  have hab : a < b := by
    simpa only [B.cuts.A_zero, B.cuts.cGR] using B.cuts.separated 0
      ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩
  refine ⟨a + (m8 q).1 * (b - a), ?_, ?_⟩
  · constructor <;> nlinarith [h.1.1, h.1.2]
  · dsimp only
    rw [← B.fbM]
    congr 1
    apply m8.injective
    simp only [m8.apply_symm_apply]
    exact Prod.ext rfl hz.symm
omit [T2Space M] in
private theorem adLW {q : Qa ℝ (Fin 2)}
    (hq : q ∈ B.rE) (hx : (m8 q).1 = 1) :
    B.coordinates q ∈ B.ajW := by
  have h := hq
  rw [B.a7A] at h
  rw [← B.cyZ]
  refine ⟨(m8 q).2, ?_, ?_⟩
  · simpa only [hx, mem_Icc] using h.2
  · apply congrArg B.coordinates
    apply m8.injective
    rw [m8.apply_symm_apply]
    exact Prod.ext hx.symm rfl
omit [T2Space M] in
private theorem adLX {q : Qa ℝ (Fin 2)}
    (hq : q ∈ B.rE) (hx : (m8 q).1 = 0) :
    B.coordinates q ∈ B.akV := by
  have h := hq
  rw [B.a7A] at h
  rw [← B.cGN]
  refine ⟨(m8 q).2, ?_, ?_⟩
  · simpa only [hx, mem_Icc] using h.2
  · apply congrArg B.coordinates
    apply m8.injective
    rw [m8.apply_symm_apply]
    exact Prod.ext hx.symm rfl
omit [T2Space M] in
theorem r23 {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz)
    (i : Fin B.interface.count) :
    C ∩ (B.pair i).lower.carrier ⊆
      {B.vertex (i.succ, true)} ∪ (if i = B.agp then B.ajW else ∅) := by
  classical
  rintro z ⟨hzC, hz⟩
  have hzB : z ∈ B.carrier := mem_iUnion.mpr ⟨(i, false), hz⟩
  rw [B.bOw] at hzB
  obtain ⟨q, hq, rfl⟩ := hzB
  have hsource := B.a2C hq
  have hp := (B.pair i).c8D (i := false) hz
  rw [B.coordinates.left_inv hsource] at hp
  have hnot : B.coordinates q ∉ interior B.carrier := disjoint_left.mp hinterior hzC
  rcases B.r22 hq hnot with hzero | hone | acR | htop
  · have hi : i = B.agr := B.kzZ (by simpa only [hzero] using hp.1)
    have hleft : (m8 q).1 = B.cut i.castSucc := by
      rw [hi, hzero]
      exact B.aJ7.symm
    have heq := (B.pair i).fGr hz
      (by simpa only [B.coordinates.left_inv hsource] using hleft)
    have ajO : (m8 q).2 = 0 := by
      have h := congrArg (fun z => m8 (B.coordinates.symm z)) heq
      rw [B.coordinates.left_inv hsource] at h
      have hs : m8.symm (B.cut i.castSucc, 0) ∈ B.coordinates.source :=
        (B.pair i).a2C (by
          simp only [dNU, mem_preimage, m8.apply_symm_apply,
            mem_ofPred_eq, mem_Icc]
          exact ⟨⟨le_rfl, (B.aof Fin.castSucc_lt_succ).le⟩, le_rfl,
            ((B.pair i).gap _ ⟨le_rfl, (B.aof Fin.castSucc_lt_succ).le⟩).le⟩)
      rw [B.coordinates.left_inv hs, m8.apply_symm_apply] at h
      exact congrArg Prod.snd h
    exact False.elim (disjoint_left.mp jG hzC (B.nxj hq ajO))
  · have hi : i = B.agp := B.nxi (by simpa only [hone] using hp.1)
    exact Or.inr (by rw [if_pos hi]; exact B.adLW hq hone)
  · exact False.elim (disjoint_left.mp jG hzC (B.nxj hq acR))
  · have adLY : (m8 (B.coordinates.symm (B.coordinates q))).2 =
        B.aur i (m8 (B.coordinates.symm (B.coordinates q))).1 := by
      rw [B.coordinates.left_inv hsource, ← B.ce4 hp.1]
      exact htop
    have heq := (B.pair i).adLT hz adLY
    exact Or.inl (by
      rw [mem_singleton_iff, heq]
      simp [vertex, (B.a1s i).2])
omit [T2Space M] in
theorem r24 {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz)
    (i : Fin B.interface.count) :
    C ∩ (B.pair i).upper.carrier ⊆
      ((B.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 ∪
        (if i = B.agr then B.akV else ∅) := by
  classical
  rintro z ⟨hzC, hz⟩
  have hzB : z ∈ B.carrier := mem_iUnion.mpr ⟨(i, true), hz⟩
  rw [B.bOw] at hzB
  obtain ⟨q, hq, rfl⟩ := hzB
  have hsource := B.a2C hq
  have hp := (B.pair i).c8D (i := true) hz
  rw [B.coordinates.left_inv hsource] at hp
  have hnot : B.coordinates q ∉ interior B.carrier := disjoint_left.mp hinterior hzC
  rcases B.r22 hq hnot with hzero | hone | acR | htop
  · have hi : i = B.agr := B.kzZ (by simpa only [hzero] using hp.1)
    exact Or.inr (by rw [if_pos hi]; exact B.adLX hq hzero)
  · have adLZ : B.cut i.succ = 1 :=
      le_antisymm (by simpa using B.aof.monotone (Fin.le_last i.succ))
        (by simpa only [hone] using hp.1.2)
    have hright : (m8 q).1 = B.cut i.succ := by
      rw [adLZ, hone]
    have heq := (B.pair i).fbN hz
      (by simpa only [B.coordinates.left_inv hsource] using hright)
    left
    rw [(B.pair i).r2Z, heq]
    exact mem_image_of_mem _ ⟨(B.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  · exact False.elim (disjoint_left.mp jG hzC (B.nxj hq acR))
  · left
    rw [(B.pair i).r2Z]
    refine ⟨(m8 q).1, hp.1, ?_⟩
    apply congrArg B.coordinates
    apply m8.injective
    rw [m8.apply_symm_apply]
    refine Prod.ext rfl ?_
    exact (B.ce4 hp.1).symm.trans htop.symm
omit [T2Space M] in
theorem oID {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz)
    {i : Fin B.interface.count} (hi : i ≠ B.agr) :
    C ∩ (B.pair i).upper.carrier ⊆
      ((B.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 := by
  simpa only [if_neg hi, union_empty] using B.r24 hinterior jG i
omit [T2Space M] in
theorem oIC {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz)
    {i : Fin B.interface.count} (hi : i ≠ B.agp) :
    C ∩ (B.pair i).lower.carrier ⊆ {B.vertex (i.succ, true)} := by
  simpa only [if_neg hi, union_empty] using B.r23 hinterior jG i
omit [T2Space M] in
theorem adL0 : B.vertex (B.agp.succ, true) ∈ B.ajW := by
  have hlast : B.agp.succ = Fin.last B.interface.count := by
    apply Fin.ext
    dsimp [agp]
    have hn := B.interface.count_pos
    omega
  change B.coordinates (m8.symm
    (B.cut B.agp.succ, B.interface.height B.agp.succ)) ∈ B.ajW
  rw [hlast, B.aId, ← B.cyZ]
  refine ⟨B.interface.height (Fin.last B.interface.count), ⟨?_, ?_⟩, rfl⟩
  · exact (B.interface.cGQ (Fin.last B.interface.count)).1.le
  · rw [B.crF, B.interface.cGM]
omit [T2Space M] in
theorem oIA {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz) :
    C ∩ (B.pair B.agp).lower.carrier ⊆ B.ajW := by
  have h := B.r23 hinterior jG B.agp
  apply h.trans
  exact union_subset (singleton_subset_iff.mpr B.adL0) (by simp)
omit [T2Space M] in
theorem oIG {C : Set M}
    (hinterior : Disjoint C (interior B.carrier)) (jG : Disjoint C B.akz) :
    C ∩ (B.pair B.agr).upper.carrier ⊆ F ''
      (segment ℝ (B.bCg 0) (B.bCg 1) ∪
        segment ℝ (B.bCg 0) (B.bCg 2)) := by
  have h := B.r24 hinterior jG B.agr
  simpa [B.lg2,
    B.lg3, image_union] using h
end ajc
end PoincareMT.Topology.Surface
end
section
open Set
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
private theorem r3J (p q : Plane) :
    adz p q '' Icc (0 : ℝ) 1 = affineSegment ℝ p q := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem adNb (b : Qj (Fin 3) ℝ Plane)
    (i : Fin 3) : affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆
      convexHull ℝ (range b) := by
  rw [affineSegment_eq_segment]
  exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
omit [T2Space M] in
theorem jxQ
    (F : Qd Plane M) (b : Qj (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3)
    {A : Set M} (hcompact : IsCompact A) (hconnected : IsPreconnected A)
    (hne : A.Nonempty)
    (hsub : A ⊆ F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) :
    ∃ a d : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1 ∧ a ≤ d ∧
      A = (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' Icc a d := by
  let e : ℝ → M := F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))
  let param : M → ℝ := fun q => b.coord (i.succAbove 1) (F.symm q)
  have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈ F.source :=
    hsource (adNb b i
      (r3J _ _ ▸ mem_image_of_mem _ ht))
  have u7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : param (e t) = t := by
    dsimp only [param, e, Function.comp_apply]
    rw [F.left_inv (hsrc t ht)]
    have acW : adz (b (i.succAbove 0)) (b (i.succAbove 1)) t =
        AffineMap.lineMap (b (i.succAbove 0)) (b (i.succAbove 1)) t := by
      simp [adz, AffineMap.lineMap_apply, add_comm]
    rw [acW, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    have hneq : i.succAbove 1 ≠ i.succAbove 0 := by
      intro h
      have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective h
      norm_num at h10
    rw [b.coord_apply_ne hneq, b.coord_apply_eq]
    ring
  have yQ (q : M) (hq : q ∈ A) : param q ∈ Icc (0 : ℝ) 1 ∧ e (param q) = q := by
    have bH1 := hsub hq
    rw [← r3J, image_image] at bH1
    obtain ⟨t, ht, rfl⟩ := bH1
    change param (e t) ∈ _ ∧ e (param (e t)) = e t
    rw [u7 t ht]
    exact ⟨ht, rfl⟩
  have htarget : A ⊆ F.target := by
    intro q hq
    rw [← (yQ q hq).2]
    exact F.map_source (hsrc _ (yQ q hq).1)
  have hcont : ContinuousOn param A :=
    (continuous_barycentric_coord b (i.succAbove 1)).comp_continuousOn
      (F.symm.continuousOn.mono htarget)
  have hC := hcompact.image_of_continuousOn hcont
  have hP := hconnected.image param hcont
  have hN := hne.image param
  have hbounds : param '' A ⊆ Icc (0 : ℝ) 1 := by
    rintro q ⟨p, hp, rfl⟩
    exact (yQ p hp).1
  refine ⟨sInf (param '' A), sSup (param '' A), hbounds (hC.sInf_mem hN),
    hbounds (hC.sSup_mem hN), csInf_le_csSup hN hC.bddBelow hC.bddAbove, ?_⟩
  rw [← eq_Icc_of_connected_compact ⟨hN, hP⟩ hC, image_image]
  apply subset_antisymm
  · intro q hq
    exact ⟨q, hq, (yQ q hq).2⟩
  · rintro q ⟨p, hp, rfl⟩
    change e (param p) ∈ A
    rwa [(yQ p hp).2]
namespace aqX
theorem jxS
    (F G : Qd Plane M) (b c : Qj (Fin 3) ℝ Plane)
    (hF : convexHull ℝ (range b) ⊆ F.source)
    (hG : convexHull ℝ (range c) ⊆ G.source)
    (hconnected : IsPreconnected ((F '' convexHull ℝ (range b)) ∩
      (G '' convexHull ℝ (range c))))
    (i j : Fin 3)
    (hleft : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))
    (hright : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆
      G '' affineSegment ℝ (c (j.succAbove 0)) (c (j.succAbove 1))) :
    aqX F G b c := by
  classical
  by_cases hne : ((F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c))).Nonempty
  · have hcompact := (((finite_range b).isCompact_convexHull ℝ).image_of_continuousOn
        (F.continuousOn.mono hF)).inter
      (((finite_range c).isCompact_convexHull ℝ).image_of_continuousOn (G.continuousOn.mono hG))
    obtain ⟨a, d, ha, hd, had, heq⟩ :=
      jxQ F b hF i hcompact hconnected hne hleft
    obtain ⟨a', d', ha', hd', kNd, heq'⟩ :=
      jxQ G c hG j hcompact hconnected hne hright
    exact .dAT i j a d a' d' ha hd ha' hd'
      (by rwa [uIcc_of_le had]) (by rwa [uIcc_of_le kNd])
  · exact .disjoint (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne))
theorem jym
    (F G : Qd Plane M) (b c : Qj (Fin 3) ℝ Plane)
    (hF : convexHull ℝ (range b) ⊆ F.source)
    (hG : convexHull ℝ (range c) ⊆ G.source)
    (A : Set Plane) (hconvex : Convex ℝ A)
    (hinter : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) =
      F '' (convexHull ℝ (range b) ∩ A))
    (l : Plane →ᵃ[ℝ] ℝ) (hsurj : Function.Surjective l)
    (kH : (∀ i, 0 ≤ l (b i)) ∨ (∀ i, l (b i) ≤ 0))
    (w8 : A ⊆ {z | l z = 0}) (j : Fin 3)
    (hright : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆
      G '' affineSegment ℝ (c (j.succAbove 0)) (c (j.succAbove 1))) :
    aqX F G b c := by
  obtain ⟨i, hi⟩ := lfO b l hsurj kH
  apply jxS F G b c hF hG ?_ i j ?_ hright
  · rw [hinter]
    exact ((convex_convexHull ℝ _).inter hconvex).isPreconnected.image F
      (F.continuousOn.mono (inter_subset_left.trans hF))
  · rw [hinter]
    exact image_mono (fun z hz => hi ⟨hz.1, w8 hz.2⟩)
end aqX
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qi (Qa ℝ (Fin 2)) M]
theorem adNf (s : Finset M) (r : M → ℝ)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target) :
    Dense (acU s r)ᶜ :=
  Poincare.Topology.lff s
    (fun x => (chartAt (Qa ℝ (Fin 2)) x).symm ''
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x))
    (fun x hx => (e6u x (htarget x hx)).isClosed)
variable [Qk (𝓡 2) ∞ M]
theorem adNg
    (s : Finset M) (r : M → ℝ) (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target)
    (hcover : (⋃ x ∈ s, (chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) (r x)) = (univ : Set M))
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    (l7 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      cjO x (r x) y (r y) ∨
        cjO y (r y) x (r x)) :
    ∃ R : Finset M, (∀ x ∈ R, x ∉ acU s r) ∧
      (∀ x ∈ R, ∀ y ∈ R,
        connectedComponentIn (acU s r)ᶜ x =
          connectedComponentIn (acU s r)ᶜ y → x = y) ∧
      (⋃ x ∈ R, closure (connectedComponentIn (acU s r)ᶜ x)) = univ := by
  have : Finite (ConnectedComponents ((acU s r)ᶜ : Set M)) :=
    r2x s r hpos htarget hcover a4A l7
  exact Poincare.Topology.adNh
    (S := (acU s r)ᶜ)
    (adNf s r htarget)
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qc M] [T2Space M]
  [Qi (Qa ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
theorem adNH
    {I : Type v} [Finite I] (edge : I → aVx M) (i : I) (p q : M)
    (hinj : InjOn (edge i).map (Icc (0 : ℝ) 1))
    (hsource : (edge i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source)
    (nZ : ∀ j, j ≠ i →
      (edge i).map '' Icc (0 : ℝ) 1 ∩ (edge j).map '' Icc (0 : ℝ) 1 ⊆
        {(edge i).map 0, (edge i).map 1})
    {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    (u6 : (edge i).map '' Icc (0 : ℝ) 1 ⊆ ar0 q r)
    (agL : ar0 q r ⊆ ⋃ j, (edge j).map '' Icc (0 : ℝ) 1) :
    ∃ u v : M,
      u ∉ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) ∧
      v ∉ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) ∧
      connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ u ≠
        connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ v ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : M,
        (edge i).map t ∈
            frontier (connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x) ↔
          connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x =
              connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ u ∨
            connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x =
              connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ v := by
  let K : Set M := ⋃ j, (edge j).map '' Icc (0 : ℝ) 1
  let T := {t : ℝ // t ∈ Ioo (0 : ℝ) 1}
  let incident (t : T) : Set M :=
    {x | (edge i).map t ∈ frontier (connectedComponentIn Kᶜ x)}
  have hpoint (t : T) : ∃ u v : M,
      u ∉ K ∧ v ∉ K ∧ connectedComponentIn Kᶜ u ≠ connectedComponentIn Kᶜ v ∧
      ∀ x : M, (edge i).map t ∈ frontier (connectedComponentIn Kᶜ x) ↔
        connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ u ∨
          connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ v := by
    obtain ⟨u, _, v, _, hu, hv, hne, hiff⟩ :=
      adNL edge i p q hinj hsource
        nZ hr htarget u6 agL t.property (s := univ) Filter.univ_mem
    exact ⟨u, v, hu, hv, hne, hiff⟩
  have aak : Continuous (fun t : T => (edge i).map t) :=
    ((edge i).smooth.continuousOn.mono Ioo_subset_Icc_self).domRestrict
  have hlocal : IsLocallyConstant incident := by
    apply (IsLocallyConstant.iff_exists_open incident).mpr
    intro t
    obtain ⟨W, U, V, amu, htW, _, _, _, cqj, cql, _, asY,
      bWK⟩ := lfi
        edge i p hinj hsource nZ t.property (s := univ) Filter.univ_mem
    obtain ⟨a, ha⟩ := cqj.nonempty
    obtain ⟨b, hb⟩ := cql.nonempty
    have htK : (edge i).map t ∈ K :=
      mem_iUnion.mpr ⟨i, ⟨t, Ioo_subset_Icc_self t.property, rfl⟩⟩
    have adOs (x : M) : (edge i).map t ∈ frontier (connectedComponentIn Kᶜ x) ↔
        connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ a ∨
          connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ b :=
      Poincare.Topology.nxG
        (amu.mem_nhds htW) asY cqj.isConnected.2 cql.isConnected.2
        ha hb htK bWK.1 bWK.2
    refine ⟨(fun t : T => (edge i).map t) ⁻¹' W,
      amu.preimage aak, htW, ?_⟩
    intro t' ht'W
    obtain ⟨u, v, _, _, huv, nxO⟩ := hpoint t'
    have hbound (x : M)
        (hx : (edge i).map t' ∈ frontier (connectedComponentIn Kᶜ x)) :
        connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ a ∨
          connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ b :=
      Poincare.Topology.r35
        (amu.mem_nhds ht'W) asY cqj.isConnected.2 cql.isConnected.2 ha hb hx
    have hu := hbound u ((nxO u).mpr (Or.inl rfl))
    have hv := hbound v ((nxO v).mpr (Or.inr rfl))
    have hpair : ({connectedComponentIn Kᶜ u, connectedComponentIn Kᶜ v} : Set (Set M)) =
        {connectedComponentIn Kᶜ a, connectedComponentIn Kᶜ b} := by
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (huv (hu.trans hv.symm)).elim
      · rw [hu, hv]
      · rw [hu, hv, pair_comm]
      · exact (huv (hu.trans hv.symm)).elim
    ext x
    change ((edge i).map t' ∈ frontier (connectedComponentIn Kᶜ x)) ↔
      (edge i).map t ∈ frontier (connectedComponentIn Kᶜ x)
    rw [nxO x, adOs x]
    change connectedComponentIn Kᶜ x ∈
        ({connectedComponentIn Kᶜ u, connectedComponentIn Kᶜ v} : Set (Set M)) ↔
      connectedComponentIn Kᶜ x ∈
        ({connectedComponentIn Kᶜ a, connectedComponentIn Kᶜ b} : Set (Set M))
    rw [hpair]
  let : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let t₀ : T := ⟨1 / 2, by norm_num⟩
  obtain ⟨u, v, hu, hv, hne, hiff⟩ := hpoint t₀
  refine ⟨u, v, hu, hv, hne, ?_⟩
  intro t ht x
  have heq := hlocal.apply_eq_of_preconnectedSpace (⟨t, ht⟩ : T) t₀
  exact (Set.ext_iff.mp heq x).trans (hiff x)
end PoincareMT.Topology.Surface
end
