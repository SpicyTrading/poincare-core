/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zN7
    (d : alJ M P p e) :
    (fun x : E2 => inner Real (M.v : E3) (d.aa7 (d.ap8 x)))
      =ᶠ[𝓝 0] (fun x => inner Real (M.v : E3) (g p) +
        d.scale * (-(x 0)^2 + (x 1)^2)) := by
  let u : E2 → E2 := fun x => Real.sqrt d.scale • x
  let t : E2 → Real := fun x => -(u x 0)^2 + (u x 1)^2
  have hzero (i : Fin 2) : Tendsto (fun x => |u x i|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x => |u x i|) := by dsimp [u]; fun_prop
    simpa [u] using hc.continuousAt.tendsto (x := (0 : E2))
  have ht : Tendsto (fun x => |t x|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x => |t x|) := by dsimp [t, u]; fun_prop
    simpa [t, u] using hc.continuousAt.tendsto (x := (0 : E2))
  filter_upwards [(hzero 0).eventually_lt_const d.r_pos,
    (hzero 1).eventually_lt_const d.r_pos,
    ht.eventually_lt_const d.avI,
    closedBall_mem_nhds (0 : E2) d.cKT] with x hx0 hx1 hxt hx
  have hs : u x ∈ agC d.r := ⟨hx0.le, hx1.le⟩
  have hi : t x ∈ Icc (-d.delta) d.delta :=
    ⟨(abs_lt.mp hxt).1.le, (abs_lt.mp hxt).2.le⟩
  have hm : (d.D ∘ g ∘ e) (u x) ∈
      (d.D ∘ g) '' {q | inner Real (M.v : E3) (g q) =
        inner Real (M.v : E3) (g p) + t x} := by
    rw [(d.eeL (t x) hi).2.1]
    exact Or.inl ⟨u x, ⟨hs, rfl⟩, rfl⟩
  obtain ⟨q, hq, heq⟩ := hm
  have ju := congrArg (fun y => inner Real (M.v : E3) y) heq
  simp only [Function.comp_apply, d.brz] at ju
  change inner Real (M.v : E3) (d.transport (d.model (d.ap8 x))) = _
  rw [d.matching x hx, ← ju, hq]
  dsimp [t, u]
  simp only [mul_pow, Real.sq_sqrt d.iO.le]
  ring
theorem qw0
    (d : alJ M P p e) :
    ∃ q : S2, inner Real (M.v : E3) (d.aa7 q) ∈
      Ioo d.ends.adT d.ends.adM ∧
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) q = 0 := by
  refine ⟨d.ap8 0, ?_, ?_⟩
  · change inner Real (M.v : E3) (d.transport (d.model (d.ap8 0))) ∈ _
    rw [d.bUz]
    simp only [sub_self, mul_zero, add_zero]
    rw [d.bYi, d.bYj]
    constructor <;> linarith [d.aIP]
  · have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞
        (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) :=
      (innerSL Real (M.v : E3)).contMDiff.comp
        (d.aa7.contMDiff.comp contMDiff_coe_sphere)
    let σ : Fin 2 → Real := ![-d.scale, d.scale]
    have hlocal := zN7 d
    have heq : (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) ∘ d.ap8
        =ᶠ[𝓝 (0 : E2)] (fun x => inner Real (M.v : E3) (g p) +
          ∑ i : Fin 2, σ i * x i ^ 2) := by
      filter_upwards [hlocal] with x hx
      simp only [Function.comp_apply]
      rw [hx]
      simp only [σ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [j6a hh d.ap8
      d.c3P d.dsb d.c3Q heq]
    exact (Poincare.Analysis.Calculus.Morse.gNY
      _ σ (by intro i; fin_cases i <;> simp [σ, ne_of_gt d.iO]) 0).mpr rfl
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
open Poincare.Geometry.Euclidean
open akl.Terminal.Reflection
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
@[simp] theorem eYZ (x : E2) :
    a5V (a5V x) = x := by
  ext i
  fin_cases i <;> rfl
@[simp] theorem zM8 (x : E2) :
    ‖a5V x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    qrP, qrQ]
  ring
@[simp] theorem afvB (x : E2) (r : Real) :
    a5V x ∈ closedBall 0 r ↔ x ∈ closedBall 0 r := by
  simp only [mem_closedBall, dist_zero_right, zM8]
@[simp] theorem iIZ (x : E2) (r : Real) :
    a5V x ∈ agC r ↔ x ∈ agC r := by
  change (|x 1| ≤ r ∧ |x 0| ≤ r) ↔ (|x 0| ≤ r ∧ |x 1| ≤ r)
  exact and_comm
@[simp] theorem qwy (x : E2) (r : Real) :
    a5V x ∈ aiU r ↔ x ∈ aiU r := by
  change (|x 1| < r ∧ |x 0| < r) ↔ (|x 0| < r ∧ |x 1| < r)
  exact and_comm
theorem zM9
    (e : Qa E2 S2) (r : Real) :
    bGL e '' aiU r = e '' aiU r := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a5V x, (qwy x r).mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a5V x, (qwy x r).mpr hx, ?_⟩
    change e (a5V (a5V x)) = e x
    rw [eYZ]
theorem qws (e : Qa E2 S2) (r : Real)
    (h : agC r ⊆ (bGL e).source) :
    agC r ⊆ e.source := by
  intro x hx
  have h' := h ((iIZ x r).mpr hx)
  have h'' := h'.2
  change a5V (a5V x) ∈ e.source at h''
  simpa only [eYZ] using h''
theorem zNa {v : E3} (hv : ‖v‖ = 1) (y : E3) (t : Real) :
    arS hv (arS hv y + (-t) • v) = y + t • v := by
  apply (aDg hv).symm.injective
  apply Prod.ext
  · change inner Real v (arS hv _) = inner Real v _
    simp only [aWU, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv]
    ring
  · change (Real ∙ v)ᗮ.orthogonalProjectionOnto (arS hv _) =
      (Real ∙ v)ᗮ.orthogonalProjectionOnto _
    simp only [jfx, map_add, map_smul,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
      smul_zero, add_zero]
theorem qwz
    {v : E3} (hv : ‖v‖ = 1) (g : S2 → E3) (p : S2)
    (e : Qa E2 S2)
    (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (r delta : Real) (strips : Fin 2 → OpenPartialHomeomorph (Real × Real) S2)
    (a b : Fin 2 → Real) (blB blC : Fin 2 → Real → Real)
    (hflat : ∀ t ∈ Icc (-delta) delta,
      (∀ i, ContinuousAt (blB i) t ∧ ContinuousAt (blC i) t ∧
        a i < blB i t ∧ blB i t < blC i t ∧ blC i t < b i) ∧
      (D ∘ arS hv ∘ g) ''
        {q | inner Real v (arS hv (g q)) =
          inner Real v (arS hv (g p)) + t} =
        (D ∘ arS hv ∘ g ∘ bGL e) ''
          (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
        (⋃ i, (fun s => arS hv (g (strips i (s, 0))) + t • v) ''
          Icc (a i) (b i)) ∧
      (D ∘ arS hv ∘ g) ''
        ({q | inner Real v (arS hv (g q)) =
          inner Real v (arS hv (g p)) + t} \
          bGL e '' aiU r) =
        ⋃ i, (fun s => arS hv (g (strips i (s, 0))) + t • v) ''
          Icc (blB i t) (blC i t)) :
    ∀ t ∈ Icc (-delta) delta,
      (∀ i, ContinuousAt (fun z => blB i (-z)) t ∧
        ContinuousAt (fun z => blC i (-z)) t ∧
        a i < blB i (-t) ∧ blB i (-t) < blC i (-t) ∧
        blC i (-t) < b i) ∧
      (((arS hv).trans D).trans (arS hv) ∘ g) ''
        {q | inner Real v (g q) = inner Real v (g p) + t} =
        (((arS hv).trans D).trans (arS hv) ∘ g ∘ e) ''
          (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
        (⋃ i, (fun s => g (strips i (s, 0)) + t • v) '' Icc (a i) (b i)) ∧
      (((arS hv).trans D).trans (arS hv) ∘ g) ''
        ({q | inner Real v (g q) = inner Real v (g p) + t} \ e '' aiU r) =
        ⋃ i, (fun s => g (strips i (s, 0)) + t • v) ''
          Icc (blB i (-t)) (blC i (-t)) := by
  intro t ht
  obtain ⟨hc, oW, hout⟩ := hflat (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hset : {q | inner Real v (arS hv (g q)) =
      inner Real v (arS hv (g p)) + -t} =
      {q | inner Real v (g q) = inner Real v (g p) + t} := by
    ext q
    simp only [mem_ofPred_eq, aWU]
    constructor <;> intro h <;> linarith
  rw [hset] at oW hout
  rw [zM9] at hout
  have aek :
      (arS hv) '' ((D ∘ arS hv ∘ g ∘ bGL e) ''
        (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = -t})) =
      (((arS hv).trans D).trans (arS hv) ∘ g ∘ e) ''
        (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) := by
    rw [image_image]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      refine ⟨a5V x, ⟨(iIZ x r).mpr hx, ?_⟩, rfl⟩
      change -(x 1)^2 + (x 0)^2 = t
      change -(x 0)^2 + (x 1)^2 = -t at hq
      linarith
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      refine ⟨a5V x, ⟨(iIZ x r).mpr hx, ?_⟩, ?_⟩
      · change -(x 1)^2 + (x 0)^2 = -t
        change -(x 0)^2 + (x 1)^2 = t at hq
        linarith
      · change arS hv (D (arS hv
          (g (e (a5V (a5V x)))))) = _
        rw [eYZ]
        rfl
  have bpj (l u : Fin 2 → Real) :
      (arS hv) '' (⋃ i,
        (fun s => arS hv (g (strips i (s, 0))) + (-t) • v) '' Icc (l i) (u i)) =
        ⋃ i, (fun s => g (strips i (s, 0)) + t • v) '' Icc (l i) (u i) := by
    simp only [image_iUnion, image_image]
    congr 1
    funext i
    apply image_congr
    intro s _
    exact zNa hv _ t
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨(hc i).1.comp continuousAt_id.neg,
      (hc i).2.1.comp continuousAt_id.neg, (hc i).2.2⟩
  · have h := congrArg (fun S => arS hv '' S) oW
    rw [image_union, aek, bpj] at h
    simpa only [image_image, Diffeomorph.coe_trans, Function.comp_def] using h
  · have h := congrArg (fun S => arS hv '' S) hout
    rw [bpj] at h
    simpa only [image_image, Diffeomorph.coe_trans, Function.comp_def] using h
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp adw
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zzB
    {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (A : axt v g B C) :
    Pairwise (fun i j : A.a67 => Disjoint (aQL A i) (aQL A j)) := by
  let cap : A.a67 → adw v g B := fun i =>
    match i with
    | .inl j => j.1.1
    | .inr j => j.1.1
  have fSG (i : A.a67) : cap i ∈ A.caps := by
    rcases i with i | i <;> exact i.1.2
  have zzC : Injective cap := by
    rintro (i | i) (j | j) hij
    · congr 1
      exact Subtype.ext (Subtype.ext hij)
    · have heq : i.1.1.center = j.1.1.center := congrArg adw.center hij
      exact False.elim (by linarith [i.2, j.2, A.bwz])
    · have heq : i.1.1.center = j.1.1.center := congrArg adw.center hij
      exact False.elim (by linarith [i.2, j.2, A.bwz])
    · congr 1
      exact Subtype.ext (Subtype.ext hij)
  have j53 (i : A.a67) : C ∩ ((cap i).chart '' closedBall (0 : E2) 1) ⊆
      A.c3O i := by
    intro q hq
    have hb := (dr8 A.caps A.eYt A.ezJ
      (cap i) (fSG i)).subset hq
    rcases i with i | i
    · change q ∈ i.1.1.chart '' sphere (0 : E2) 1 at hb
      rw [← (A.lower i.1.1 i.1.2 i.2).boundary] at hb
      obtain ⟨u, rfl⟩ := hb
      exact mem_image_of_mem _ ⟨mem_univ _, le_rfl, i.2.le⟩
    · change q ∈ i.1.1.chart '' sphere (0 : E2) 1 at hb
      rw [← (A.upper i.1.1 i.1.2 i.2).boundary] at hb
      obtain ⟨u, rfl⟩ := hb
      change (A.upper i.1.1 i.1.2 i.2).chart (u, i.1.1.center) ∈
        (A.upper i.1.1 i.1.2 i.2).region
      rw [(A.upper i.1.1 i.1.2 i.2).cnr]
      exact mem_image_of_mem _ ⟨mem_univ _, i.2.le, le_rfl⟩
  have qp8 (i : A.a67) : aQL A i =
      A.c3O i ∪ (cap i).chart '' closedBall (0 : E2) 1 := by
    rcases i with i | i <;> rfl
  let : Std.Symm (fun D E : adw v g B =>
      Disjoint (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) :=
    ⟨fun _ _ h => h.symm⟩
  intro i j hij
  have rP := A.pairwise_disjoint hij
  have adJ := A.eYt.forall (fSG i) (fSG j)
    (fun hh => hij (zzC hh))
  rw [qp8 i, qp8 j]
  apply disjoint_left.mpr
  intro q hq hq'
  rcases hq with hq | hq <;> rcases hq' with hq' | hq'
  · exact disjoint_left.mp rP hq hq'
  · exact disjoint_left.mp rP hq
      (j53 j ⟨A.j54 i hq, hq'⟩)
  · exact disjoint_left.mp rP
      (j53 i ⟨A.j54 j hq', hq⟩) hq'
  · exact disjoint_left.mp adJ hq hq'
private theorem zzD {v : E3} {f g : S2 → E3}
    (P : amr v f g) : Injective f → Injective g := by
  induction P with
  | refl => exact id
  | minus S next ih => exact fun _ => ih S.fqX.isEmbedding.injective
  | plus S next ih => exact fun _ => ih S.fqY.isEmbedding.injective
theorem qp9
    {f : S2 → E3} {M : ama f} {g : S2 → E3}
    {P : amr (M.v : E3) (fun q => M.D (f q)) g}
    {p : S2} {e : Qa E2 S2}
    (d : alJ M P p e) :
    Pairwise (fun i j : Fin 3 => Disjoint (d.C i) (d.C j)) := by
  have hg : Injective g := zzD P M.embedding.isEmbedding.injective
  intro i j hij
  have hsource := zzB d.ends
    (show d.labels i ≠ d.labels j from fun hh => hij (d.labels.injective hh))
  apply disjoint_left.mpr
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
  have hqq : q' = q := hg (d.flatten.injective heq)
  subst q'
  exact disjoint_left.mp hsource hq hq'
end Poincare.Manifold.kG.akl.Terminal
end
end
