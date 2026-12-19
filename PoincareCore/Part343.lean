/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import PoincareCore.Part332
import PoincareCore.Part333
import PoincareCore.Part336
import PoincareCore.Part334
import PoincareCore.Part337
import PoincareCore.Part340
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => ContDiff
local notation:max "Qe" => ContDiffOn
local notation:max "Qf" => DifferentiableAt
local notation:max "Qg" => ContDiffAt
local notation:max "Qh" => HasCompactSupport
local notation:max "Qi" => PartialDiffeomorph
local notation:max "Qj" => IsCompact
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => OpenPartialHomeomorph
local notation:max "Qm" => TopologicalSpace
local notation:max "Qn" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxSize 2048
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qm X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (x₀ : G.jN.wA b)
private noncomputable local instance cIM :
    Qb (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qc ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qb
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qc ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qb (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qc ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vJo
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (F : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p F)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hsrc : ∀ s ∈ nU τ₁ τ₂, p.curve (s ^ 2) ∈ U)
    {D : Set ℝ} (hsub : nU τ₁ τ₂ ⊆ D)
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ D)
    (lB : ∀ s ∈ D, (θ s).val = T - s ^ 2)
    (v : ℝ → EuclideanSpace ℝ (Fin n))
    (hv : ∀ s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      v s = deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) :
    let u := fun s => (lift (p.curve (s ^ 2))).2.val
    let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgL b θ x₀
    ∀ s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      HasDerivAt (fun r => M08.aPc (B (r, u r)) (v r))
        (M08.aQC
          (M08.auF D (G.jN.wA b) B (s, u s))
          (M08.auF D (G.jN.wA b) V (s, u s)) (v s)) s := by
  let C := Icc (Real.sqrt τ₁) (Real.sqrt τ₂)
  have hCD : C ⊆ D := hsub
  let u := fun s => (lift (p.curve (s ^ 2))).2.val
  let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgL b θ x₀
  let Vp := cgL b (fun s => (lift (p.curve (s ^ 2))).1) x₀
  have hB : ContDiffOn ℝ ∞ B (D ×ˢ (G.jN.wA b : Set _)) :=
    gAE (G.jN.wA b) (G.jN.metric b).metric
      (G.jN.metric b).smooth T x₀ (fun s hs => by
        rw [← lB s hs]
        exact (θ s).property)
  have hV : ContDiffOn ℝ ∞ V (D ×ˢ (G.jN.wA b : Set _)) :=
    ijQ b θ x₀ j5 hθ
  have hVe : EqOn V Vp (C ×ˢ (G.jN.wA b : Set _)) := by
    intro z hz
    have ht : θ z.1 = (lift (p.curve (z.1 ^ 2))).1 := Subtype.ext
      ((lB z.1 (hsub hz.1)).trans
        (c1u p b lift hright (c1y p hz.1) (hsrc _ hz.1)).symm)
    simp only [V, Vp, cgL, ht]
  have hPd := o1I p b lift x₀ v8 j5 F atM
    hU hlift hright le_rfl le_rfl hsrc
  dsimp only
  intro s hs
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have huS : u s ∈ G.jN.wA b := (lift (p.curve (s ^ 2))).2.property
  have hDB := lwk (G.jN.wA b).isOpen B hB hCD hsC huS
  have hDV : M08.auF C (G.jN.wA b) Vp (s, u s) =
      M08.auF D (G.jN.wA b) V (s, u s) := by
    rw [← lwk (G.jN.wA b).isOpen V hV hCD hsC huS]
    unfold M08.auF
    rw [fderivWithin_congr' hVe ⟨hsC, huS⟩]
  have hd := hPd s hs
  change HasDerivAt (fun r => M08.aPc (B (r, u r)) (deriv u r))
    (M08.aQC
      (M08.auF C (G.jN.wA b) B (s, u s))
      (M08.auF C (G.jN.wA b) Vp (s, u s)) (deriv u s)) s at hd
  have ayH := congrArg₂ (fun A B => M08.aQC A B (deriv u s)) hDB hDV
  have aev := congrArg
    (M08.aQC
      (M08.auF D (G.jN.wA b) B (s, u s))
      (M08.auF D (G.jN.wA b) V (s, u s))) (hv s hs).symm
  apply (hd.congr_deriv (ayH.trans aev)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  rw [hv r hr]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w6e {J : Set ℝ} (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : U = univ) (s : ℝ) (hs : s ∈ I) (x₀ : C.carrier) :
    ¬ Qj (univ : Set C.carrier) := by
  subst U
  intro hcompact
  have htime : a + s / Q ∈ J := (e.forward s hs x₀).property
  let d := ase htime
  let f : C.carrier → cZ := d ∘ e.forward s hs
  let g : cZ → C.carrier := e.inverse s hs ∘ d.symm
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    d.contMDiff.comp (contMDiffOn_univ.mp (e.aa6 s hs))
  have hg : Qn (𝓡 3) (𝓡 3) ∞ g (range f) := by
    apply (e.yF s hs).comp d.symm.contMDiff.contMDiffOn
    rintro y ⟨z, rfl⟩
    exact ⟨z, mem_univ _, d.symm_apply_apply (e.forward s hs z)⟩
  have hleft : Function.LeftInverse g f := by
    intro z
    change e.inverse s hs (d.symm (d (e.forward s hs z))) = z
    exact (congrArg (e.inverse s hs) (d.symm_apply_apply (e.forward s hs z))).trans
      (e.tA s hs (mem_univ z))
  have hcomp : g ∘ f = id := funext hleft
  have hbij (z : C.carrier) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f z) := by
    have hd := mfderivWithin_comp z
      ((hg (f z) (mem_range_self z)).mdifferentiableWithinAt (by simp))
      ((hf.mdifferentiable (by simp) z).mdifferentiableWithinAt (s := univ))
      (fun y (_hy : y ∈ univ) => mem_range_self y)
      (uniqueMDiffWithinAt_univ (I := 𝓡 3) (x := z))
    rw [hcomp, mfderivWithin_univ, mfderivWithin_univ, mfderiv_id] at hd
    have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) f z) := by
      apply Function.LeftInverse.injective (g := mfderivWithin (𝓡 3) (𝓡 3) g (range f) (f z))
      intro v
      exact (congrArg (fun L => L v) hd).symm
    let L : Qa ℝ (Fin 3) →ₗ[ℝ] Qa ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) f z).toLinearMap
    have hL : Function.Injective L := hinj
    have hsurj : Function.Surjective L := (LinearMap.injective_iff_surjective (f := L)).mp hL
    exact ⟨hinj, hsurj⟩
  have hopen : IsOpenMap f := isOpenMap_iff_nhds_le.mpr
    (fun z => (Poincare.bVy (hf z) (hbij z)).ge)
  have py0 : Qj (range f) := by
    simpa only [image_univ] using hcompact.image hf.continuous
  have w6f : IsOpen (range f) := by
    simpa only [image_univ] using hopen univ isOpen_univ
  have hclopen : IsClopen (range f) := ⟨py0.isClosed, w6f⟩
  have hrange : range f = univ := hclopen.eq_univ ⟨f x₀, mem_range_self x₀⟩
  exact noncompact_univ cZ (hrange ▸ py0)
theorem lR5 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    {J : Set ℝ} (L : ab9 (afJ P E t x ht hR) J) :
    ¬ Qj (univ : Set L.limit.rS.carrier) := by
  intro hcompact
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover L.exhaustion.space
    L.exhaustion.ak0 (by rw [L.exhaustion.bDj])
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  have oL : L.exhaustion.space k = univ := univ_subset_iff.mp hk
  exact w6e E.flow.base.flow (L.embedding k) oL 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ L.limit.base hcompact
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w6g {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ I)
    (c : amy → C.carrier)
    (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (heven : ∀ p : amy, c (-p.1, p.2) = c p)
    (agO : ∀ q : aZ, c (q, 0) ∈ U) : False := by
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq cZ (by norm_num : (0 : ℝ) ≤ 1)
  let q₀ : aZ :=
    ⟨v₀, by simpa only [Metric.mem_sphere, dist_zero_right] using hv₀⟩
  have htime : a + s / Q ∈ J := (e.forward s hs (c (q₀, 0))).property
  let d := ase htime
  let f₀ : C.carrier → cZ := d ∘ e.forward s hs
  have hf₀ : Qn (𝓡 3) (𝓡 3) ∞ f₀ U :=
    d.contMDiff.comp_contMDiffOn (e.aa6 s hs)
  have b2m (z : C.carrier) (hz : z ∈ U) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f₀ z) := by
    have hreg := (e.aa6 s hs).contMDiffAt (hU.mem_nhds hz)
    have hf := hreg.mdifferentiableAt (by simp)
    rw [mfderiv_comp z (d.contMDiff.mdifferentiable (by simp) _) hf]
    exact (d.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (e.mfderiv_injective hU s hs hz)
  let f : cZ → cZ := (f₀ ∘ c) ∘ aOF q₀
  have hvalid (x : cZ) (hx : x ∈ Metric.sphere (0 : cZ) 1) :
      c (aOF q₀ x) ∈ U := by
    rw [lRZ q₀ (⟨x, hx⟩ : aZ)]
    exact agO ⟨x, hx⟩
  have hsmooth (x : cZ) (hx : x ∈ Metric.sphere (0 : cZ) 1) :
      Qg ℝ 1 f x := by
    have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
    have ho := hf₀.contMDiffAt (hU.mem_nhds (hvalid x hx))
    have hcomp := (ho.comp (aOF q₀ x) (hc.contMDiff _)).comp x
      (itR q₀ hx0)
    exact contMDiffAt_iff_contDiffAt.mp (hcomp.of_le (by simp))
  have h5Z (x : cZ) : f (-x) = f x := by
    by_cases hx : x = 0
    · simp only [hx, neg_zero]
    · change f₀ (c (aOF q₀ (-x))) = f₀ (c (aOF q₀ x))
      rw [jRg q₀ hx, heven]
  obtain ⟨x, hx, fVR⟩ := w6h f hsmooth h5Z
  apply fVR
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  have ho := (hf₀.contMDiffAt (hU.mem_nhds (hvalid x hx))).mdifferentiableAt (by simp)
  have hp := (itR q₀ hx0).mdifferentiableAt (by simp)
  have hc' := hc.mdifferentiable (by simp) (aOF q₀ x)
  rw [← mfderiv_eq_fderiv]
  rw [mfderiv_comp x (ho.comp _ hc') hp,
    mfderiv_comp (aOF q₀ x) ho hc']
  exact ((b2m _ (hvalid x hx)).comp
    ((hc (aOF q₀ x)).mfderivToContinuousLinearEquiv (by simp)).injective).comp
      (w5v q₀ hx0)
theorem w57 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    {J : Set ℝ} (L : ab9 (afJ P E t x ht hR) J)
    (c : amy → L.limit.rS.carrier)
    (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (heven : ∀ p : amy, c (-p.1, p.2) = c p) : False := by
  have hcompact : Qj (range (fun q : aZ => c (q, 0))) :=
    isCompact_range (hc.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover L.exhaustion.space
    L.exhaustion.ak0 (by rw [L.exhaustion.bDj]; exact subset_univ _)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  exact w6g E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
    c hc heven (fun q => hk (mem_range_self q))
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable def dqj {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ I) (htime : a + s / Q ∈ J) :
    Qi (𝓡 3) (𝓡 3) C.carrier cZ ∞ := by
  let d := ase htime
  let f : C.carrier → cZ := d ∘ e.forward s hs
  let g : cZ → C.carrier := e.inverse s hs ∘ d.symm
  have hf : Qn (𝓡 3) (𝓡 3) ∞ f U :=
    d.contMDiff.comp_contMDiffOn (e.aa6 s hs)
  have hgf (x : C.carrier) (hx : x ∈ U) : g (f x) = x :=
    (congrArg (e.inverse s hs) (d.symm_apply_apply (e.forward s hs x))).trans
      (e.tA s hs hx)
  refine {
    toFun := f
    invFun := g
    source := U
    target := f '' U
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := ?_
    left_inv' := hgf
    right_inv' := ?_
    open_source := hU
    open_target := ?_
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := ?_
  }
  · rintro y ⟨x, hx, rfl⟩
    exact (hgf x hx).symm ▸ hx
  · rintro y ⟨x, hx, rfl⟩
    exact congrArg f (hgf x hx)
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    have hreg := (e.aa6 s hs).contMDiffAt (hU.mem_nhds hx)
    have hderiv : Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
      rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
        (hreg.mdifferentiableAt (by simp))]
      exact (d.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        (e.mfderiv_injective hU s hs hx)
    let L : Qa ℝ (Fin 3) →ₗ[ℝ] Qa ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) f x).toLinearMap
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective (f := L)).mp hderiv
    rw [← Poincare.bVy
      (hf.contMDiffAt (hU.mem_nhds hx)) ⟨hderiv, hsurj⟩]
    exact image_mem_map (hU.mem_nhds hx)
  · apply (e.yF s hs).comp d.symm.contMDiff.contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, (d.symm_apply_apply (e.forward s hs x)).symm⟩
theorem w5O {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hI : IsPreconnected I) (hU : IsOpen U) {s r : ℝ} (hs : s ∈ I) (hr : r ∈ I)
    {x : C.carrier} (hx : x ∈ U) (v w : Qk (𝓡 3) x) :
    e.abL s hs x v w =
      Q * (F.metric (a + s / Q)).inner (e.forward r hr x).val
        (mfderiv (𝓡 3) (𝓡 3) (fun y => (e.forward r hr y).val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y => (e.forward r hr y).val) x w) := by
  let d := ase (e.forward s hs x).property
  have heq : EqOn (d ∘ e.forward s hs) (fun y => (e.forward r hr y).val) U :=
    fun _ hy => lRY F e hI hy hs hr
  have ae3 := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq
  have hderiv : mfderiv (𝓡 3) (𝓡 3) (d ∘ e.forward s hs) x =
      mfderiv (𝓡 3) (𝓡 3) (fun y => (e.forward r hr y).val) x := ae3.mfderiv_eq
  have hreg := (e.aa6 s hs).contMDiffAt (hU.mem_nhds hx)
  have hd (v : Qk (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) =
        mfderiv (𝓡 3) (𝓡 3) (fun y => (e.forward r hr y).val) x v :=
    (mfderiv_comp_apply x (d.contMDiff.mdifferentiable (by simp) _)
      (hreg.mdifferentiableAt (by simp)) v).symm.trans
        (congrArg (fun L => L v) hderiv)
  change Q * (F.metric (a + s / Q)).inner (d (e.forward s hs x))
    (mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v))
    (mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w)) = _
  rw [hd v, hd w]
  exact congrArg (fun y : cZ => Q * (F.metric (a + s / Q)).inner y
    (mfderiv (𝓡 3) (𝓡 3) (fun z => (e.forward r hr z).val) x v)
    (mfderiv (𝓡 3) (𝓡 3) (fun z => (e.forward r hr z).val) x w)) (heq hx)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
theorem w5U
    (f : n6 → ℝ) (p : Qa ℝ (Fin 3))
    (r : ℕ) (v : Fin r → Qa ℝ (Fin 3)) :
    iteratedFDeriv ℝ r (f ∘ wP) p v =
      iteratedFDeriv ℝ r f (wP p)
        (fun i => wP (v i)) := by
  have h := wP.iteratedFDerivWithin_comp_right f
    uniqueDiffOn_univ (mem_univ (wP p)) r
  have he := congrArg (fun A => A v) h
  simpa only [preimage_univ, iteratedFDerivWithin_univ,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe] using he
private theorem w5V
    {V : Type*} [Qb V] [Qc ℝ V]
    {f : V → ℝ} {p : V} (hf : Qg ℝ ∞ f p) (v w : V) :
    (fderiv ℝ (fderiv ℝ f) p w) v =
      fderiv ℝ (fun y => fderiv ℝ f y v) p w := by
  have hd : Qf ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt
  convert! (congrArg (fun L : V →L[ℝ] ℝ => L w) h.fderiv).symm using 1
end PoincareMT.lN
namespace PoincareMT.acF
theorem w5W {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hk : 2 ≤ ⌊epsilon⁻¹⌋₊) {r : ℕ} (hr : r ≤ 2)
    (i j : Fin 3) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun p : n6 =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) p i j -
        ab6 u (chartAt (Qa ℝ (Fin 2)) q) p i j)
        (0, s) (fun k => oK (a k))| < 52 * epsilon := by
  have hB := h.cGb q (0, s) hs i j
  have hG := (lN.a22 u q i j).contDiffAt (x := (0, s))
  interval_cases r
  · have hb := h.ewK he hlo hu (z := (q, s)) hs (Nat.zero_le _) ![i, j]
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num [abt] at hb
    simp only [iteratedFDeriv_zero_apply]
    linarith
  · have hb := h.w5R he hlo hu q s hs (by omega) ![a 0, i, j]
    change |fderiv ℝ (fun p : n6 =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) p i j)
      (0, s) (oK (a 0))| < 8 * epsilon at hb
    rw [iteratedFDeriv_one_apply]
    have hd := (hB.differentiableAt (by simp)).hasFDerivAt.sub
      (lN.lRU u q s i j)
    have hd' : fderiv ℝ (fun p : n6 =>
        vh B (chartAt (Qa ℝ (Fin 2)) q) p i j -
          ab6 u (chartAt (Qa ℝ (Fin 2)) q) p i j) (0, s) =
        fderiv ℝ (fun p : n6 =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) p i j)
          (0, s) := by
      convert! hd.fderiv using 1
      simp only [sub_zero]
    have heq := congrArg (fun L : n6 →L[ℝ] ℝ =>
      |L (oK (a 0))|) hd'
    exact heq.trans_lt (hb.trans_le (by linarith))
  · have hb := h.w5S he hlo hu q s hs hk ![a 0, a 1, i, j]
    dsimp only at hb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at hb
    rw [iteratedFDeriv_two_apply, lN.w5V (hB.sub hG)]
    exact hb
end PoincareMT.acF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.aiF
noncomputable def w7V {g₀ : k5}
    {F : anL g₀} {t epsilon : ℝ}
    (N : zS (aNe F.base.flow) t epsilon) :
    ah5 epsilon⁻¹ N.center.val := by
  have ht : t ∈ Ico 0 F.base.lifetime := N.center.property
  let e := ase ht
  refine {
    length_pos := inv_pos.mpr N.epsilon_pos
    carrier := e.symm ⁻¹' N.carrier
    rO := N.rO.preimage e.symm.continuous
    coordinate := e ∘ N.cO
    inverse := N.dD ∘ e.symm
    baW := ?_
    aZ1 := ?_
    aZ2 := ?_
    inverse_domain := fun x hx => N.aa3 (e.symm x) hx
    av5 := e.contMDiff.comp_contMDiffOn N.acz
    yF := N.afX.comp e.symm.contMDiff.contMDiffOn
      (fun _ hx => hx)
    brd := ?_
  }
  · apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      have hm : N.cO z ∈ N.carrier :=
        (N.cO_eq (z.1, ⟨z.2, hz.2⟩)) ▸
          (N.coordinate (z.1, ⟨z.2, hz.2⟩)).property
      exact (congrArg (fun y => y ∈ N.carrier)
        (e.symm_apply_apply (N.cO z))).mpr hm
    · intro x hx
      refine ⟨N.dD (e.symm x),
        ⟨mem_univ _, N.aa3 (e.symm x) hx⟩, ?_⟩
      exact (congrArg e (N.dD_right (e.symm x) hx)).trans
        (e.apply_symm_apply x)
  · intro z hz
    exact (congrArg N.dD (e.symm_apply_apply (N.cO z))).trans
      ((congrArg N.dD
      (N.cO_eq (z.1, ⟨z.2, hz.2⟩)).symm).trans
        (N.dD_left (z.1, ⟨z.2, hz.2⟩)))
  · intro x hx
    exact (congrArg e (N.dD_right (e.symm x) hx)).trans
      (e.apply_symm_apply x)
  · have hc := N.aay
    rw [N.amF] at hc
    obtain ⟨z, hz, hcenter⟩ := hc
    have hz0 : z.2 = 0 := hz.2
    refine ⟨z.1, ?_⟩
    exact (congrArg (fun s : ℝ => e (N.cO (z.1, s))) hz0.symm).trans
      (congrArg e hcenter)
noncomputable def pza (P : aov)
    (atlas : a4w) {g₀ : k5}
    {F : anL g₀} {t epsilon : ℝ}
    (N : zS (aNe F.base.flow) t epsilon)
    (he : epsilon < 1 / 2) :
    a6W atlas F t epsilon N.center.val (Ioc (-1 : ℝ) 0) := by
  let Q := (F.connection t).aF N.center.val
  have hscalar : ((aNe F.base.flow).connection t).aF N.center = Q :=
    scalar_eq P F.base.flow N.center.property N.center.val
  have hQ : 0 < Q := N.aiy.trans_eq hscalar
  have jg : N.scale⁻¹ ^ 2 = Q := by
    calc
      _ = (((aNe F.base.flow).connection t).aF
          N.center ^ (-1 / 2 : ℝ))⁻¹ ^ 2 :=
        congrArg (fun r : ℝ => r⁻¹ ^ 2) N.bII
      _ = Q := by
        rw [hscalar, ← Real.rpow_neg hQ.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hQ.le]
        norm_num
  have ht : t ∈ Ico 0 F.base.lifetime := N.center.property
  let e := ase ht
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by norm_num
  have hmem (z : amy) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
      N.cO z ∈ N.carrier :=
    (N.cO_eq (z.1, ⟨z.2, hz⟩)) ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
  refine {
    agF := N.center.property
    epsilon_pos := N.epsilon_pos
    aiJ := he
    ahx := hQ
    patch := w7V N
    eTu := ?_
    close := ?_
  }
  · intro u hu
    have h := (N.alC.forward u hu N.center).property
    change t + u / N.scale⁻¹ ^ 2 ∈ Ico 0 F.base.lifetime at h
    rwa [jg] at h
  · apply jRh _ N.aj0
    intro u hu z hz v w
    unfold avJ
    rw [dif_pos hu]
    have hp := w5u F.base.flow N.alC isPreconnected_Ioc
      N.rO hzero (fun y hy => N.bWY hzero y hy) hu (hmem z hz)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)
    refine hp.trans ?_
    have hd (v : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
        mfderiv (𝓡 3) (𝓡 3) e (N.cO z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (e ∘ N.cO) z v :=
      (congrArg (fun L => L v) (e.mfderiv_comp (by simp) N.cO z)).symm
    change N.scale⁻¹ ^ 2 * (F.metric (t + u / N.scale⁻¹ ^ 2)).inner
      (e (N.cO z))
      (mfderiv (𝓡 3) (𝓡 3) e (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v))
      (mfderiv (𝓡 3) (𝓡 3) e (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)) = _
    rw [hd v, hd w, jg]
    rfl
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
theorem w6s {n : ℕ} {M : Type*} [Qm M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (b : Module.Basis (Fin n) ℝ (Qk (𝓡 n) x)) :
    D.z6 x = ∑ i, ∑ j, ∑ a, ∑ c,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        ((Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ a c *
          (D.e4 x (b i) (b a) * D.e4 x (b j) (b c))) := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := M13.a9V D x
  let e := g.orthonormalBasis x
  let C : Qk (𝓡 n) x →ₗ[ℝ] Qk (𝓡 n) x →ₗ[ℝ] ℝ :=
    ∑ a, (B.flip (e a)).smulRight (B.flip (e a))
  have hC (u v : Qk (𝓡 n) x) : C u v = ∑ a, B u (e a) * B v (e a) := by
    simp only [C, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.flip_apply]
  have hinner (i j : Fin n) : C (b i) (b j) = ∑ a, ∑ c,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ a c *
        (D.e4 x (b i) (b a) * D.e4 x (b j) (b c)) := by
    rw [hC]
    exact cew ((B (b i)).smulRight (B (b j))) b e
  calc
    D.z6 x = ∑ a, C (e a) (e a) := by
      simp only [hC, pow_two, aO.z6, B, e, M13.cGF]
    _ = ∑ i, ∑ j,
        (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * C (b i) (b j) :=
      cew C b e
    _ = _ := by simp only [hinner, Finset.mul_sum]
theorem w6t {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ m ≤ 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => (aiq k).z6 (adQ k)) atTop (𝓝 (D.z6 p)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hI (i j : Fin n) :
      Tendsto (fun k => (Matrix.of (fun a c => (aa1 k).inner (adQ k) (b a) (b c)))⁻¹ i j)
        atTop (𝓝 ((Matrix.of (fun a c => g.inner p (b a) (b c)))⁻¹ i j)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (E n) ℝ).continuous.tendsto _).comp
      (lR8 adQ p b i j 0
        (fun m hm => nQ m (by omega)))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hR (u v : E n) : Tendsto (fun k => (aiq k).e4 (adQ k) u v) atTop
      (𝓝 (D.e4 p u v)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (E n) ℝ).continuous.tendsto _).comp
      (lR7 aiq D adQ p u v 0 nQ)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  simp_rw [w6s _ _ b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro c _
  exact (hI i j).mul ((hI a c).mul ((hR (b i) (b a)).mul (hR (b j) (b c))))
theorem w6u {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ m ≤ 4, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => (aiq k).laplacian (aiq k).aF (adQ k) +
      2 * (aiq k).z6 (adQ k)) atTop
      (𝓝 (D.laplacian D.aF p + 2 * D.z6 p)) :=
  (w6v aiq D adQ p nQ).add
    (tendsto_const_nhds.mul (w6t aiq D adQ p
      (fun m hm => nQ m (by omega))))
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem lG0 (P : aov)
    {g₀ : k5} (E : agj g₀)
    {t : ℝ} (ht : t ∈ Ico 0 E.flow.base.lifetime)
    (p : (slice (Ico 0 E.flow.base.lifetime) t).carrier) (r : ℝ) :
    Qj (closure ((metric E.flow.base.flow t).ball p r)) := by
  let : ConnectedSpace (slice (Ico 0 E.flow.base.lifetime) t).carrier :=
    (ase ht).toHomeomorph.connectedSpace_iff.mpr inferInstance
  exact Proofs.M09.bri (metric E.flow.base.flow t)
    ((fbh P E.flow.base.flow ht).mpr (E.complete t ht)) p r
theorem w6a (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop) :
    bT0 (afJ P E t x ht hR) := by
  intro A _
  exact Eventually.of_forall (fun k => lG0 P E (ht k) _ _)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
variable (P : aov) {g₀ : k5}
  (E : agj g₀)
  (t : ℕ → ℝ) (x : ℕ → cZ)
  (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
  (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
  (N : cSS E.flow)
theorem w6b (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ y ∈ (afJ P E t x ht hR).aj2 k A,
      chx ((afJ P E t x ht hR).flow k)
        ⟨((afJ P E t x ht hR).base k).1, y⟩ N.kappa N.radius :=
  Eventually.of_forall (fun k y _ => asd P E.flow N (ht k) y)
theorem w6d (A T : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW (afJ P E t x ht hR) k A T N.kappa N.radius) := by
  let S := afJ P E t x ht hR
  filter_upwards [(pzp P E t x ht hR).eventually_ge_atTop T] with k hk
  have htime : ∀ s ∈ Ioc (-T) 0, t k + s / S.scale k ∈ Ico 0 E.flow.base.lifetime := by
    intro s hs
    exact pxK (ht k) (S.aez k) hk ⟨hs.1.le, hs.2⟩
  let e := gGA E.flow.base.flow (ht k) (S.scale k) (S.aez k)
    (Ioc (-T) 0) (S.aj2 k A) htime
  refine ⟨{ embedding := e, aL2 := ?_, asd := ?_ }⟩
  · intro h₀ y _
    exact lSl E.flow.base.flow (ht k) (S.scale k)
      (S.aez k) _ _ htime h₀ y
  · intro s hs y _
    exact asd P E.flow N (htime s hs) (e.forward s hs y)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aiP
theorem xcZ {delta epsilon : ℝ} {B : ℝ → abl}
    (h : aiP delta (Ioc (-1 : ℝ) 0) B)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (eta : ℝ) (jh : eta ≤ 1)
    (cQ : ((⌊epsilon⁻¹⌋₊ + 1 : ℕ) : ℝ) *
      (18 + 32 * 2 ^ (⌊epsilon⁻¹⌋₊ + 2)) * delta ^ 2 < epsilon ^ 2)
    (axC : ∀ u ≤ 0, ∀ z v w,
      B u z v w = (1 + 2 * u) * B 0 z v w - 2 * u * B (-1 / 2) z v w) :
    aiP epsilon (Ioc (-(1 + eta)) 0) B := by
  obtain ⟨hs, b, hb, hbound⟩ := h.pzF hd hde
    (fun u hu => hu.2.trans_lt zero_lt_one)
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by norm_num
  have kF : (-1 / 2 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by norm_num
  have hs0 := hs 0 hzero
  have hsh := hs (-1 / 2) kF
  refine ⟨?_, ((⌊epsilon⁻¹⌋₊ + 1 : ℕ) : ℝ) *
    (18 + 32 * 2 ^ (⌊epsilon⁻¹⌋₊ + 2)) * delta ^ 2, cQ, ?_⟩
  · intro u hu q a b
    have hcoeff : (fun p : n6 =>
        vh (B u) (chartAt (Qa ℝ (Fin 2)) q) p a b) =
        fun p => (1 + 2 * u) * vh (B 0)
          (chartAt (Qa ℝ (Fin 2)) q) p a b -
          2 * u * vh (B (-1 / 2))
            (chartAt (Qa ℝ (Fin 2)) q) p a b := by
      funext p
      exact axC u hu.2 _ _ _
    rw [hcoeff]
    exact (contDiffOn_const.mul (hs0 q a b)).sub (contDiffOn_const.mul (hsh q a b))
  · intro u hu z hz
    exact lN.w8P B axC epsilon hs0 hsh
      ⌊epsilon⁻¹⌋₊ u ⟨by linarith [hu.1], hu.2⟩ z hz (delta ^ 2) (sq_nonneg delta)
      ((hbound 0 hzero z hz).trans hb.le) ((hbound (-1 / 2) kF z hz).trans hb.le)
end PoincareMT.aiP
namespace PoincareMT.lN
theorem xc1 (epsilon d : ℝ) (he : 0 < epsilon) (hd : 0 < d) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧ delta ≤ d ∧
      ((⌊epsilon⁻¹⌋₊ + 1 : ℕ) : ℝ) *
        (18 + 32 * 2 ^ (⌊epsilon⁻¹⌋₊ + 2)) * delta ^ 2 < epsilon ^ 2 := by
  let C : ℝ := ((⌊epsilon⁻¹⌋₊ + 1 : ℕ) : ℝ) *
    (18 + 32 * 2 ^ (⌊epsilon⁻¹⌋₊ + 2))
  have hlim : Tendsto (fun delta : ℝ => C * delta ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun delta : ℝ => C * delta ^ 2) 0 := by fun_prop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      hc.tendsto.mono_left    nhdsWithin_le_nhds
  have mo : ∀ᶠ delta : ℝ in 𝓝[>] 0, 0 < delta := self_mem_nhdsWithin
  have cQ := hlim.eventually (Iio_mem_nhds (sq_pos_of_pos he))
  have clG : ∀ᶠ delta : ℝ in 𝓝[>] 0, delta < min epsilon d :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min he hd))
  obtain ⟨delta, hdelta, hbound, abE⟩ := (mo.and (cQ.and clG)).exists
  exact ⟨delta, hdelta, (abE.trans_le (min_le_left _ _)).le,
    (abE.trans_le (min_le_right _ _)).le, hbound⟩
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set VectorField
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ip" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qm M] [ChartedSpace V M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
theorem xcs
    (N : ais K) (q : aZ)
    (F : M → V) (Z : V → V) (p : V)
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (N.cover (ak1 q p))) :
    eb2 N q (mpullback (𝓡 3) (𝓡 3) F Z) p =
      pullback ℝ (F ∘ (N.cover ∘ ak1 q)) Z p := by
  have jU : (mfderivWithin (𝓡 3) (𝓡 3) (N.cover ∘ ak1 q) univ p).IsInvertible := by
    simpa only [mfderivWithin_univ] using lTr N q p
  have fO := mpullbackWithin_comp_of_right
    (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
    (f := N.cover ∘ ak1 q) (g := F) («V» := Z)
    (s := univ) (t := univ) (x₀ := p) hF.mdifferentiableWithinAt
    (fun _ _ => mem_univ _) (uniqueMDiffWithinAt_univ (𝓡 3)) jU
  have aAA : (mfderivWithin (𝓡 3) Ip (ak1 q) univ p).IsInvertible := by
    simpa only [mfderivWithin_univ] using fWg q p
  have kJ := mpullbackWithin_comp_of_right
    (I := 𝓡 3) (I' := Ip) (I'' := 𝓡 3)
    (f := ak1 q) (g := N.cover) («V» := mpullback (𝓡 3) (𝓡 3) F Z)
    (s := univ) (t := univ) (x₀ := p)
    (N.aY4.contMDiff.mdifferentiable (by simp) _).mdifferentiableWithinAt
    (fun _ _ => mem_univ _) (uniqueMDiffWithinAt_univ (𝓡 3)) aAA
  simp only [mpullbackWithin_univ] at fO kJ
  simpa only [eb2, mpullback_eq_pullback] using! (fO.trans kJ).symm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Ip" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qm M] [ChartedSpace V M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
theorem lTq (N : bfV K)
    (q : aZ) : ContMDiff (𝓡 3) (𝓡 3) ∞
      (N.identification ∘ ak1 q) :=
  N.identification.contMDiff.comp (chE q)
theorem iuk (N : bfV K)
    (q : aZ) (x : V) :
    (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x).IsInvertible := by
  have hN := N.identification.isLocalDiffeomorph
  have hNi : (mfderiv Ip (𝓡 3) N.identification (ak1 q x)).IsInvertible :=
    ⟨hN.mfderivToContinuousLinearEquiv (by simp) _, rfl⟩
  rw [mfderiv_comp x (N.identification.contMDiff.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x)]
  exact hNi.comp (fWg q x)
noncomputable def dUo (N : bfV K)
    (t : ℝ) (q : aZ) : RiemannianMetric 3 V :=
  RiemannianMetric.cyF
    ((K.flow.metric t).c7 (N.identification ∘ ak1 q))
    (contDiff_iff_contDiffAt.mpr fun x =>
      (K.flow.metric t).aii (lTq N q x))
    (fun x u v => (K.flow.metric t).symm (N.identification (ak1 q x))
      (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x u)
      (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x v))
    (fun x v hv => (K.flow.metric t).pos (N.identification (ak1 q x))
      (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x v)
      (fun hz => hv ((iuk N q x).injective
        (hz.trans (map_zero (mfderiv (𝓡 3) (𝓡 3)
          (N.identification ∘ ak1 q) x)).symm))))
noncomputable def iui (N : bfV K)
    (t : ℝ) (q : aZ) : aO (dUo N t q) :=
  (dUo N t q).a6k
theorem iuj (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (q : aZ) (x u v : V) :
    (dUo N t q).inner x u v =
      (eUy N.sphere t q).inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2 := by
  change (K.flow.metric t).inner (N.identification (ak1 q x))
    (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x u)
    (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) x v) = _
  rw [mfderiv_comp_apply x (N.identification.contMDiff.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x),
    mfderiv_comp_apply x (N.identification.contMDiff.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x), N.bTz t ht]
  rw [bvZ.bmR, dEI, dEI]
  rfl
theorem xcg (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (q : aZ) (x u v : V) :
    HasDerivWithinAt (fun s => (dUo N s q).inner x u v)
      (-2 * (iui N t q).e4 x u v) (Iic 0) t := by
  let f := N.identification ∘ ak1 q
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : V,
      (dUo N t q).inner y a b = (K.flow.metric t).inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) :=
    Eventually.of_forall fun _ _ _ => rfl
  have asQ := (iui N t q).ewE
    (K.flow.connection t) (lTq N q x)
    (Eventually.of_forall (iuk N q)) d7 u v
  rw [asQ]
  exact K.flow.equation t ht (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem xdS {A : ℝ → ℝ} {epsilon s : ℝ}
    (he : 0 < epsilon)
    (lZ : acF epsilon 0 (bDn A 1))
    (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) : |A s - 2| < 4 * epsilon := by
  let q : aZ := ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  have h := lZ.ewK he (by norm_num) (by norm_num)
    (z := (q, s)) hs (Nat.zero_le _) ![0, 0]
  dsimp only at h
  have acN : ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
      (chartAt (Qa ℝ (Fin 2)) q q, s) 0 0 = 2 := by
    rw [fWh]
    norm_num
  have hh : |A s / 2 * 2 - 2| < (2 : ℝ) ^ 2 * epsilon := by
    simpa only [abt, lS1,
    Matrix.cons_val_zero, Matrix.cons_val_one, acN, oK,
    pow_zero, pow_one, one_pow, mul_zero, sub_zero, add_zero, zero_mul,
    Fin.isValue, Matrix.head_cons, one_mul, mul_one] using h
  norm_num at hh
  exact hh
theorem xdT {A : ℝ → ℝ} {epsilon : ℝ}
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2)
    (lZ : acF epsilon 0 (bDn A 1)) : A 0 < 4 := by
  have h := xdS he lZ
    (show (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ from
      ⟨neg_neg_of_pos (inv_pos.mpr he), inv_pos.mpr he⟩)
  have hh := (abs_lt.mp h).2
  linarith only [hh, aSk]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w3Z
    (P : kD.{0}) {g₀ : k5}
    (H : aHV g₀) (G : ao0 g₀)
    {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime) :
    ∀ t ∈ Icc 0 T, ∀ x : cZ,
      H.bDf⁻¹ ≤ (G.flow.connection t).aF x := by
  let c := H.bDf⁻¹
  have hc : 0 < c := inv_pos.mpr H.cJv
  have hsub : Icc 0 T ⊆ Ico 0 G.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_lt aFN⟩
  obtain ⟨K, hK, hRm⟩ := G.bf1 T hT.le aFN
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      (G.flow.connection t).iQ x ≤ K := (le_abs_self _).trans (hRm t ht x)
  let f : ℝ → cZ → ℝ := fun t x => -c + (G.flow.connection t).aF x
  have hcont : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.add (G.flow.bAa.continuousOn.mono
      (prod_mono hsub Subset.rfl))
  have hsmooth (t : ℝ) (ht : t ∈ Ioc 0 T) (x : cZ) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) x :=
    contMDiffAt_const.add (G.flow.atH t (hsub ⟨ht.1.le, ht.2⟩) x)
  have oC (x : cZ) : 0 ≤ f 0 x := by
    have aeF (g h : RiemannianMetric 3 cZ)
        (D : aO g) (D' : aO h) (heq : g = h) (hD : HEq D D') :
        D.aF x = D'.aF x := by
      subst h
      cases eq_of_heq hD
      rfl
    change 0 ≤ -c + (G.flow.connection 0).aF x
    rw [aeF _ _ _ _ G.aPW G.b6J]
    dsimp only [c]
    linarith [(H.fUs x).1]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      -(9 * K + c) ≤ f t x := by
    have hb := M10.cS3 (G.flow.metric t) (G.flow.connection t) x
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at hb
    have nW := (abs_le.mp hb).1
    change -(9 * K + c) ≤ -c + (G.flow.connection t).aF x
    linarith [hnorm t ht x]
  have alz (t : ℝ) (ht : t ∈ Ioc 0 T) (x : cZ) :
      ∃ v : ℝ, HasDerivWithinAt (fun s => f s x) v (Icc 0 T) t ∧
        (G.flow.connection t).laplacian (f t) x + 0 * f t x ≤ v := by
    have hd := (P.ay4 3 cZ _ G.flow t
      (hsub ⟨ht.1.le, ht.2⟩) x).mono hsub
    refine ⟨_, hd.const_add (-c), ?_⟩
    change (G.flow.connection t).laplacian
      (fun y => -c + (G.flow.connection t).aF y) x + 0 * f t x ≤ _
    rw [eob _
      (G.flow.atH t (hsub ⟨ht.1.le, ht.2⟩) x), zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
  have h := w30 P G hT aFN
    (show 0 ≤ 9 * K + c by positivity) (le_refl 0) f hcont hsmooth oC hbound alz
  intro t ht x
  have hh := h t ht x
  change 0 ≤ -c + (G.flow.connection t).aF x at hh
  linarith
theorem w31
    (P : kD.{0}) {g₀ : k5}
    (H : aHV g₀) (G : ao0 g₀)
    {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) (x : cZ) :
    H.bDf⁻¹ ≤ (G.flow.connection t).aF x := by
  let T := (t + G.lifetime) / 2
  have hT : 0 < T := by dsimp only [T]; linarith [G.ayl, ht.1]
  have aFN : T < G.lifetime := by dsimp only [T]; linarith [ht.2]
  exact w3Z P H G hT aFN t
    ⟨ht.1, by dsimp only [T]; linarith [ht.2]⟩ x
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open M04
theorem w3x {g₀ : k5}
    (G : ao0 g₀) {s c : ℝ} (hs : s ∈ Ico 0 G.lifetime) (hc : 0 < c)
    {S : Set cZ} (y : cZ × dda)
    (hyS : y.1 ∈ interior S) {ψ : cZ → ℝ}
    (eqp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ y.1)
    (fmh : ψ y.1 = bAZ G 0 s y.1)
    (fc2 : ∀ᶠ a in 𝓝 y.1, bAZ G 0 s a ≤ ψ a)
    (hmin : ∀ z : cZ × dda, z.1 ∈ S →
      dEH G s y + c * bAZ G 0 s y.1 ≤
        dEH G s z + c * bAZ G 0 s z.1) :
    ∃ vq : ℝ, HasDerivWithinAt (fun t => dEH G t y)
        vq (Ico 0 G.lifetime) s ∧
      -(c * (G.flow.connection s).laplacian ψ y.1) + dEH G s y *
        ((G.flow.connection s).aF y.1 - 2 * dEH G s y) ≤ vq := by
  let q := dEH G
  let μ := bAZ G (0 : cZ) s
  let w := q s y + c * μ y.1
  let f : cZ → ℝ := fun a => -w + c * ψ a
  have hf : Qg ℝ ∞ f y.1 :=
    contDiffAt_const.add (contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.mp eqp))
  have hpos : ∀ᶠ a in 𝓝 y.1, ∀ u v : cZ,
      0 ≤ (G.flow.connection s).jW a u v u v +
        f a * aj1 (G.flow.metric s) a u v := by
    filter_upwards [fc2, isOpen_interior.mem_nhds hyS] with a ha haS u v
    have nW (p : cZ × cZ) (hp : p ∈ a7S 3) :
        w - c * ψ a ≤ (G.flow.connection s).oH a p.1 p.2 := by
      have hm := hmin (a, ⟨p, hp⟩) (interior_subset haS)
      have hu := mul_le_mul_of_nonneg_left ha hc.le
      change w ≤ (G.flow.connection s).oH a p.1 p.2 + c * μ a at hm
      change c * μ a ≤ c * ψ a at hu
      linarith
    have hh := pxY (G.flow.connection s) a (w - c * ψ a) nW u v
    dsimp only [f]
    nlinarith only [hh]
  have acN := jQZ (G.flow.metric s) y.1 y.2.property
  have hR : q s y * aj1 (G.flow.metric s) y.1 y.2.val.1 y.2.val.2 =
      (G.flow.connection s).jW y.1 y.2.val.1 y.2.val.2 y.2.val.1 y.2.val.2 :=
    div_mul_cancel₀ _ acN.ne'
  have aag : (G.flow.connection s).jW y.1
      y.2.val.1 y.2.val.2 y.2.val.1 y.2.val.2 +
      f y.1 * aj1 (G.flow.metric s) y.1 y.2.val.1 y.2.val.2 = 0 := by
    dsimp only [f]
    rw [fmh]
    change _ + (-(q s y + c * μ y.1) + c * μ y.1) * _ = 0
    nlinarith only [hR]
  obtain ⟨vq, hdq, itF⟩ := w3y G.flow
    hs y.2.property hf hpos aag
  have w3z : (G.flow.connection s).laplacian f y.1 =
      c * (G.flow.connection s).laplacian ψ y.1 := by
    have hcs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun a => c * ψ a) y.1 :=
      contMDiffAt_const.mul eqp
    rw [show f = fun a => -w + c * ψ a from rfl,
      eob _ hcs (-w),
      aO.beZ]
  rw [w3z] at itF
  exact ⟨vq, hdq, itF⟩
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
noncomputable def cB5
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  cB6 g r - bP5 g r +
    bP5 g r * cB6 g r * r ^ 2
noncomputable def a0W
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  cB6 g r + cTe g r * r ^ 2 -
    bP5 g r - r * deriv (bP5 g) r +
    bP5 g r * r ^ 2 *
      (bP5 g r + cB6 g r +
        cTe g r * r ^ 2)
theorem w2R
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    D.curvature (r • e 2) (e 0) (e 1) (e 1) =
        cB5 g r • e 0 ∧
      D.curvature (r • e 2) (e 0) (e 2) (e 2) =
        a0W g r • e 0 ∧
      D.curvature (r • e 2) (e 1) (e 2) (e 2) =
        a0W g r • e 1 := by
  have hx : (r • e 2 : cZ) ≠ 0 := by
    intro h
    have hh := congrArg (fun v : cZ => v 2) h
    simp only [e, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      if_true, mul_one, PiLp.zero_apply] at hh
    exact hr.ne' hh
  have hn : ‖r • e 2‖ = r := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hc (u v : cZ) := itz D nY hx u v
  have hd (u v w : cZ) :=
    w2S D nY hx u v w
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [D.bZJ, hd, hd] <;>
    simp_rw [aO.aeZ, hc] <;>
    simp only [hn, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial] <;>
    change (_ : cZ) = (_ : cZ) <;>
    ext i <;> fin_cases i <;>
    simp [e, EuclideanSpace.inner_single_right,
      cB5, a0W] <;>
    field_simp [hr.ne'] <;> ring
theorem eUj
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    D.jW (r • e 2) (e 0) (e 1) (e 0) (e 1) =
        aEZ g r * cB5 g r ∧
      D.jW (r • e 2) (e 0) (e 2) (e 0) (e 2) =
        aEZ g r * a0W g r ∧
      D.jW (r • e 2) (e 1) (e 2) (e 1) (e 2) =
        aEZ g r * a0W g r := by
  obtain ⟨h01, h02, h12⟩ := w2R D nY hr
  change g.inner _ (D.curvature _ _ _ _) _ = _ ∧
    g.inner _ (D.curvature _ _ _ _) _ = _ ∧
    g.inner _ (D.curvature _ _ _ _) _ = _
  rw [h01, h02, h12]
  simp only [eUk g nY, PiLp.smul_apply, smul_eq_mul]
  simp [e]
end PoincareMT.lN.Uniqueness
end
section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal Manifold
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
attribute [local instance] kNh kNi
  kNj kNk
theorem sUt {p q : ℕ}
    {O K : Set (Qa ℝ (Fin p))} (hO : IsOpen O) (hK : Qj K) (hKO : K ⊆ O)
    (A : Qa ℝ (Fin p) → Qa ℝ (Fin q) →L[ℝ] ℝ)
    (c : Qa ℝ (Fin p) → ℝ)
    (hA : Qe ℝ 1 A O) (hc : Qe ℝ 1 c O) :
    ∃ (F : Qa ℝ (Fin p) × Qa ℝ (Fin q) → ℝ) (C : ℝ),
      Qd ℝ 1 F ∧ 0 < C ∧
      (∀ z, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ 2)) ∧
      ∀ x ∈ K, ∀ v : Qa ℝ (Fin q),
        F =ᶠ[𝓝 (x, v)] fun z => A z.1 z.2 + c z.1 := by
  let N : Qa ℝ (Fin p) × (ℝ × Qa ℝ (Fin q)) → ℝ :=
    fun z => A z.1 z.2.2 + z.2.1 * c z.1
  apply nWP hO hK hKO (fun z => A z.1 z.2 + c z.1) N
    (show (-2 : ℝ) ≤ -1 by norm_num)
  · exact ((hA.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)).clm_apply
      contDiff_snd.contDiffOn).add
        (hc.comp contDiff_fst.contDiffOn (fun _ hx => hx.1))
  · intro x hx t v _ _
    have hAc := (hA.contDiffAt (hO.mem_nhds hx)).comp (x, t, v) contDiffAt_fst
    have hcc := (hc.contDiffAt (hO.mem_nhds hx)).comp (x, t, v) contDiffAt_fst
    exact (hAc.clm_apply contDiffAt_snd.snd).add (contDiffAt_snd.fst.mul hcc)
  · intro x _ t ht v
    dsimp only [N]
    simp only [map_smul, smul_eq_mul, Real.rpow_neg_one]
    field_simp
def eIV {m : ℕ} (C : a8P m) (a : Fin m) (i : Fin 2)
    (z : Qa ℝ (Fin ((2 + m) + (m + m)))) : ℝ :=
  C.asX (bB5 z).1 (bB5 z).2 (aVq a i)
theorem sUu {m : ℕ} (C : a8P m)
    {O K : Set (aW × Qa ℝ (Fin m))}
    (hO : IsOpen O) (hK : Qj K) (hKO : K ⊆ O)
    (hA : Qe ℝ 1 C.principal O) (hc : Qe ℝ 1 C.be5 O)
    (a : Fin m) (i : Fin 2) :
    ∃ (F : Qa ℝ (Fin ((2 + m) + (m + m))) → ℝ) (D : ℝ),
      Qd ℝ 1 F ∧ 0 < D ∧
      (∀ z, ‖fderiv ℝ F z‖ ≤ D * (1 + ‖z‖ ^ 2)) ∧
      ∀ x ∈ K, ∀ q : Qa ℝ (Fin m) × Qa ℝ (Fin m),
        F =ᶠ[𝓝 (bB5.symm (x, q))] eIV C a i := by
  let P := Qa ℝ (Fin (2 + m))
  let Q := Qa ℝ (Fin (m + m))
  let ep : P ≃L[ℝ] aW × Qa ℝ (Fin m) := EuclideanSpace.finAddEquivProd
  let eq : Q ≃L[ℝ] Qa ℝ (Fin m) × Qa ℝ (Fin m) :=
    EuclideanSpace.finAddEquivProd
  let ee : Qa ℝ (Fin ((2 + m) + (m + m))) ≃L[ℝ] P × Q :=
    EuclideanSpace.finAddEquivProd
  let A : P → Q →L[ℝ] ℝ := fun z =>
    ((C.principal (ep z)).flip (aVq a i)).comp eq.toContinuousLinearMap
  let c : P → ℝ := fun z => C.be5 (ep z) (aVq a i)
  have hAc : Qe ℝ 1 A (ep ⁻¹' O) := by
    apply contDiffOn_clm_apply.mpr
    intro q
    change ContDiffOn ℝ 1 (fun z => C.principal (ep z) (eq q) (aVq a i)) _
    exact ((hA.comp ep.contDiff.contDiffOn (fun _ hx => hx)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hcc : Qe ℝ 1 c (ep ⁻¹' O) :=
    (hc.comp ep.contDiff.contDiffOn (fun _ hx => hx)).clm_apply contDiffOn_const
  obtain ⟨B, D, hB, hD, hDB, he⟩ := sUt
    (hO.preimage ep.continuous) (hK.image ep.symm.continuous)
    (by rintro _ ⟨z, hz, rfl⟩; simpa only [mem_preimage, ep.apply_symm_apply] using hKO hz)
    A c hAc hcc
  obtain ⟨D', hD', hbound⟩ := nWQ hB hD hDB ee.toContinuousLinearMap
  refine ⟨B ∘ ee, D', hB.comp ee.contDiff, hD', hbound, ?_⟩
  intro x hx q
  have hpoint : ee (bB5.symm (x, q)) = (ep.symm x, eq.symm q) :=
    ee.apply_symm_apply _
  have ht : Tendsto ee (𝓝 (bB5.symm (x, q))) (𝓝 (ep.symm x, eq.symm q)) := by
    simpa only [hpoint] using
      (ee.continuous.continuousAt.tendsto (x := bB5.symm (x, q)))
  have heq := (he (ep.symm x) (mem_image_of_mem _ hx) (eq.symm q)).comp_tendsto ht
  filter_upwards [heq] with z hz
  simp only [Function.comp_apply] at hz
  change B (ee z) = _
  rw [hz]
  rfl
theorem bB4.nWR {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (C : a8P m)
    {O : Set (aW × Qa ℝ (Fin m))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O)
    (hA : Qe ℝ 1 C.principal O) (hc : Qe ℝ 1 C.be5 O)
    (a : Fin m) (k i : Fin 2) :
    IntegrableOn (fun x => fderiv ℝ (eIV C a k) (crl u V x)
      (c7W V G.k8 i x)) (ball center (G.radius / 2)) ∧
      aaK i
        (fun x => fderiv ℝ (eIV C a k) (crl u V x)
          (c7W V G.k8 i x))
        (fun x => C.asX (x, u x) (V 0 x, V 1 x) (aVq a k))
        (ball center (G.radius / 2)) := by
  let K := (fun x => (x, u x)) '' closedBall center G.radius
  have hK : Qj K := (isCompact_closedBall _ _).image_of_continuousOn
    (continuousOn_id.prodMk G.a8N)
  have hKO : K ⊆ O := by rintro _ ⟨x, hx, rfl⟩; exact hmap hx
  obtain ⟨F, D, hF, hD, hb, he⟩ := sUu C hO hK hKO hA hc a k
  have heq (x : aW) (hx : x ∈ closedBall center G.radius) :
      F =ᶠ[𝓝 (crl u V x)] eIV C a k :=
    he (x, u x) (mem_image_of_mem _ hx) (V 0 x, V 1 x)
  obtain ⟨hJ, hW, hw⟩ := G.nWS
  have hr : 0 < G.radius / 2 := half_pos G.radius_pos
  have hrR : G.radius / 2 < G.radius := half_lt_self G.radius_pos
  have hsub := ball_subset_ball (x := center) hrR.le
  let : IsFiniteMeasure (volume.restrict (ball center G.radius)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball center G.radius) < ⊤)⟩
  have hi := (nWT hJ (hW i) hF hD hb).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hd := gmB hr hrR hJ hW hw hF hD hb i
  have hderiv : (fun x => fderiv ℝ F (crl u V x)
      (c7W V G.k8 i x)) =ᵐ[volume.restrict (ball center (G.radius / 2))]
        fun x => fderiv ℝ (eIV C a k) (crl u V x)
          (c7W V G.k8 i x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [(heq x (ball_subset_closedBall (hsub hx))).fderiv_eq]
  refine ⟨hi.congr hderiv, gmC hd ?_ hderiv.symm⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have ht := (heq x (ball_subset_closedBall (hsub hx))).self_of_nhds.symm
  simpa only [eIV, crl, bB5.apply_symm_apply] using ht
theorem sUv {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m))
    (v : aW × Qa ℝ (Fin m))
    (H : Qa ℝ (Fin m) × Qa ℝ (Fin m))
    (hA : Qf ℝ C.principal z) (hc : Qf ℝ C.be5 z)
    (a : Fin m) (i : Fin 2) :
    fderiv ℝ (eIV C a i) (bB5.symm (z, q))
      (bB5.symm (v, H)) =
        (C.principal z H + fderiv ℝ C.principal z v q + fderiv ℝ C.be5 z v)
          (aVq a i) := by
  let B := fun p : (aW × Qa ℝ (Fin m)) ×
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) => C.asX p.1 p.2
  have hB : Qf ℝ B (z, q) :=
    ((hA.comp (z, q) differentiableAt_fst).clm_apply differentiableAt_snd).add
      (hc.comp (z, q) differentiableAt_fst)
  change fderiv ℝ ((fun p => B p (aVq a i)) ∘ bB5)
    (bB5.symm (z, q)) (bB5.symm (v, H)) = _
  rw [bB5.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    bB5.apply_symm_apply]
  rw [fderiv_clm_apply hB (differentiableAt_const _)]
  simp only [fderiv_fun_const, add_apply, ContinuousLinearMap.comp_apply,
    Pi.zero_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  change (fderiv ℝ (fun p => C.asX p.1 p.2) (z, q) (v, H)) (aVq a i) = _
  rw [C.nWz z q hA hc v H]
  rfl
theorem sUs {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (S : bsC u V center R) (C : a8P m)
    (aqc : S.asX = C.asX) (hsource : S.source = C.source)
    (G : bB4 u V center R)
    {O : Set (aW × Qa ℝ (Fin m))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O)
    (hA : Qe ℝ 1 C.principal O) (hc : Qe ℝ 1 C.be5 O) :
    ∀ᵐ x ∂volume.restrict (ball center (G.radius / 2)),
      C.dks (x, u x) (fun i j => G.k8 i j x) +
        C.g9W (x, u x) (fun i => V i x) = 0 := by
  let r := G.radius / 2
  have hrG : r < G.radius := half_lt_self G.radius_pos
  have hrR : r ≤ R := hrG.le.trans G.bgR.le
  have hsub := ball_subset_ball (x := center) hrR
  let : IsFiniteMeasure (volume.restrict (ball center R)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball center R) < ⊤)⟩
  have hF (a : Fin m) (i : Fin 2) : IntegrableOn
      (fun x => C.asX (x, u x) (V 0 x, V 1 x) (aVq a i)) (ball center R) := by
    have ht : IntegrableOn (S.cOV a i) (ball center R) :=
      (S.gnr.1 a i).integrable (by norm_num)
    change IntegrableOn (fun x => S.asX (x, u x) (V 0 x, V 1 x)
      (aVq a i)) (ball center R) at ht
    rwa [aqc] at ht
  have hb (a : Fin m) : IntegrableOn
      (fun x => C.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1))
      (ball center R) := by
    have ht : IntegrableOn (S.cYu a) (ball center R) := S.gnr.2 a
    change IntegrableOn (fun x => S.source (x, u x) (V 0 x, V 1 x)
      (EuclideanSpace.single a 1)) (ball center R) at ht
    rwa [hsource] at ht
  have hae : ∀ᵐ x ∂volume.restrict (ball center r), ∀ a : Fin m,
      (∑ i : Fin 2, fderiv ℝ (eIV C a i) (crl u V x)
        (c7W V G.k8 i x)) +
          C.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1) = 0 := by
    rw [ae_all_iff]
    intro a
    apply nWU isOpen_ball
      (fun i => (hF a i).mono_set hsub)
      (fun i => (G.nWR C hO hmap hA hc a i i).1)
      ((hb a).mono_set hsub)
      (fun i => (G.nWR C hO hmap hA hc a i i).2)
    intro phi hp hpc hps
    have heq := S.gnp a hp hpc (hps.trans hsub)
    simp only [bsC.cOV, bsC.cYu,
      aqc, hsource] at heq
    have hD (x : aW) (hx : x ∉ ball center r) (i : Fin 2) :
        fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
        (fun ht => hx (hps (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) ht)))
    have hp0 (x : aW) (hx : x ∉ ball center r) : phi x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hps ht))
    rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by simp only [hD x hx.2, mul_zero, Finset.sum_const_zero]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by rw [hp0 x hx.2, mul_zero])] at heq
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxr
  have xQ : (x, u x) ∈ O := hmap
    (closedBall_subset_closedBall hrG.le (ball_subset_closedBall hxr))
  have hAc := (hA.contDiffAt (hO.mem_nhds xQ)).differentiableAt (by norm_num)
  have hcc := (hc.contDiffAt (hO.mem_nhds xQ)).differentiableAt (by norm_num)
  have hsplit (a : Fin m) (i : Fin 2) :
      fderiv ℝ (eIV C a i) (crl u V x)
        (c7W V G.k8 i x) =
          C.principal (x, u x) (G.k8 0 i x, G.k8 1 i x) (aVq a i) +
            (fderiv ℝ C.principal (x, u x) (EuclideanSpace.single i 1, V i x) (V 0 x, V 1 x) +
              fderiv ℝ C.be5 (x, u x) (EuclideanSpace.single i 1, V i x))
                (aVq a i) := by
    rw [crl, c7W, sUv C _ _ _ _ hAc hcc]
    simp only [add_apply, add_assoc]
  ext a
  have he := hx a
  simp_rw [hsplit, Finset.sum_add_distrib] at he
  change (∑ i : Fin 2, C.principal (x, u x)
    (G.k8 0 i x, G.k8 1 i x) (aVq a i)) +
      (C.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1) +
        ∑ i : Fin 2, (fderiv ℝ C.principal (x, u x) (EuclideanSpace.single i 1, V i x)
          (V 0 x, V 1 x) + fderiv ℝ C.be5 (x, u x)
            (EuclideanSpace.single i 1, V i x)) (aVq a i)) = 0
  linarith only [he]
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal Manifold
noncomputable section
namespace PoincareMT.q6
private abbrev E (m : ℕ) := Qa ℝ (Fin m)
private abbrev aXT (m : ℕ) := E m × E m
local instance aeY0 {F : Type*}
    [Qb F] [Qc ℝ F] :
    Qb (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeY1 {F : Type*}
    [Qb F] [Qc ℝ F] :
    Qc ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance aeY2 {m : ℕ} :
    Qb (aXT m →L[ℝ] E m →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeY3 {m : ℕ} :
    Qc ℝ (aXT m →L[ℝ] E m →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
def dku {k m : ℕ} (A : E m →L[ℝ] E m) : E (k * m) →L[ℝ] E (k * m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 fun a =>
      let j := (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).symm a
      A (ajH j.1 v) j.2
    map_add' := by intro v w; ext a; simp
    map_smul' := by intro c v; ext a; simp
  }
theorem fEQ {k m : ℕ} (A : E m →L[ℝ] E m) (j : Fin k) (v : E (k * m)) :
    ajH j (dku A v) = A (ajH j v) := by
  ext a
  change A (ajH ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).symm
    (finProdFinEquiv (j, a))).1 v) ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).symm
      (finProdFinEquiv (j, a))).2 = A (ajH j v) a
  simp only [Equiv.symm_apply_apply]
theorem ji1 {k m : ℕ} {v w : E (k * m)}
    (h : ∀ j : Fin k, ajH j v = ajH j w) : v = w := by
  ext a
  obtain ⟨⟨j, a⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).surjective a
  exact congrArg (fun v : E m => v a) (h j)
def nW2 {k m : ℕ} : (E m →L[ℝ] E m) →L[ℝ] E (k * m) →L[ℝ] E (k * m) :=
  LinearMap.toContinuousLinearMap {
    toFun := dku
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro v
      apply ji1
      intro j
      simp only [add_apply, map_add, fEQ]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro v
      apply ji1
      intro j
      simp only [smul_apply, map_smul, fEQ, RingHom.id_apply]
  }
def g90 {k m : ℕ} (L : E m ≃L[ℝ] E m) : E (k * m) ≃L[ℝ] E (k * m) where
  toLinearEquiv := {
    toLinearMap := (dku L.toContinuousLinearMap).toLinearMap
    invFun := dku L.symm.toContinuousLinearMap
    left_inv := by
      intro v
      apply ji1
      intro j
      change ajH j (dku L.symm.toContinuousLinearMap
        (dku L.toContinuousLinearMap v)) = ajH j v
      simp only [fEQ, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    right_inv := by
      intro v
      apply ji1
      intro j
      change ajH j (dku L.toContinuousLinearMap
        (dku L.symm.toContinuousLinearMap v)) = ajH j v
      simp only [fEQ, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
  }
  continuous_toFun := (dku L.toContinuousLinearMap).continuous
  continuous_invFun := (dku L.symm.toContinuousLinearMap).continuous
theorem ji0 {k m : ℕ} (L : E m ≃L[ℝ] E m)
    (j : Fin k) (v : E (k * m)) :
    ajH j (g90 L v) = L (ajH j v) :=
  fEQ L.toContinuousLinearMap j v
theorem sUP {m : ℕ} (C : a8P m)
    (z : aW × E (3 * m)) (H : Fin 2 → Fin 2 → E (3 * m)) (j : Fin 3) :
    ajH j (C.bdv.dks z H) =
      C.dks (z.1, ajH (0 : Fin 3) z.2)
        (fun i k => ajH j (H i k)) := by
  classical
  ext a
  change C.bdv.dks z H (finProdFinEquiv (j, a)) = _
  simp only [a8P.dks, a8P.bdv,
    dkr, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    gny]
  simp only [apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl
def eIT.bdv {m : ℕ} {C : a8P m}
    {O : Set (aW × E m)} {delta : ℝ}
    (N : eIT C O delta) (hdelta : 0 ≤ delta) :
    eIT C.bdv
      {z | (z.1, ajH (0 : Fin 3) z.2) ∈ O} delta where
  c7V := g90 N.c7V
  normalizer z := dku (N.normalizer (z.1, ajH (0 : Fin 3) z.2))
  jiY := by
    have hp : Qd ℝ ∞ (fun z : aW × E (3 * m) =>
        (z.1, ajH (0 : Fin 3) z.2)) := by fun_prop
    exact nW2.contDiff.comp_contDiffOn
      (N.jiY.comp hp.contDiffOn (fun _ hz => hz))
  jiZ := by
    intro z hz H
    let p := (z.1, ajH (0 : Fin 3) z.2)
    let L := g90 (k := 3) N.c7V
    let D := dku (k := 3) (N.normalizer p)
    let R := (∑ i : Fin 2, H i i) - D (C.bdv.dks z H)
    have hb (j : Fin 3) : ajH j (L R) =
        N.c7V ((∑ i : Fin 2, ajH j (H i i)) -
          N.normalizer p (C.dks p (fun i k => ajH j (H i k)))) := by
      rw [ji0]
      dsimp only [R, D]
      rw [map_sub, map_sum, fEQ, sUP]
    have hs (j : Fin 3) : ‖ajH j (L R)‖ ^ 2 ≤
        delta ^ 2 * ∑ i : Fin 2, ∑ k : Fin 2, ‖N.c7V (ajH j (H i k))‖ ^ 2 := by
      rw [hb]
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (N.jiZ p hz (fun i k => ajH j (H i k))) 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg _)] at h
      exact h
    have en9 (i k : Fin 2) :
        (∑ j : Fin 3, ‖N.c7V (ajH j (H i k))‖ ^ 2) = ‖L (H i k)‖ ^ 2 := by
      simpa only [L, ji0] using g91 (L (H i k))
    have hsum : ‖L R‖ ^ 2 ≤
        delta ^ 2 * ∑ i : Fin 2, ∑ k : Fin 2, ‖L (H i k)‖ ^ 2 := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
      rw [g91, ← Finset.mul_sum] at hh
      have he : (∑ j : Fin 3, ∑ i : Fin 2, ∑ k : Fin 2,
          ‖N.c7V (ajH j (H i k))‖ ^ 2) =
          ∑ i : Fin 2, ∑ k : Fin 2, ‖L (H i k)‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [en9]
      rwa [he] at hh
    have yT := Real.sq_sqrt (show 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2,
        ‖L (H i k)‖ ^ 2 from Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hright : 0 ≤ delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2, ‖L (H i k)‖ ^ 2) :=
      mul_nonneg hdelta (Real.sqrt_nonneg _)
    change ‖L R‖ ≤ delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2, ‖L (H i k)‖ ^ 2)
    nlinarith [norm_nonneg (L R)]
theorem a8P.nWC {m : ℕ} (C : a8P m)
    {O : Set (aW × E m)} (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ C.principal O) (hc : ContDiffOn ℝ ∞ C.be5 O)
    (hB : ContDiffOn ℝ ∞ C.boe O) (hd : ContDiffOn ℝ ∞ C.bB6 O) :
    let P : Set (aW × E (3 * m)) := {z | (z.1, ajH (0 : Fin 3) z.2) ∈ O}
    ContDiffOn ℝ ∞ C.bdv.principal P ∧ ContDiffOn ℝ ∞ C.bdv.be5 P ∧
      ContDiffOn ℝ ∞ C.bdv.boe P ∧ ContDiffOn ℝ ∞ C.bdv.bB6 P := by
  classical
  let p (z : aW × E (3 * m)) := (z.1, ajH (0 : Fin 3) z.2)
  let q (z : aW × E (3 * m)) := (ajH (1 : Fin 3) z.2,
    ajH (2 : Fin 3) z.2)
  have hp : ContDiff ℝ ∞ p := by fun_prop
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hall (z : aW × E (3 * m)) (hz : p z ∈ O) :
      ContDiffAt ℝ ∞ C.bdv.principal z ∧ ContDiffAt ℝ ∞ C.bdv.be5 z ∧
        ContDiffAt ℝ ∞ C.bdv.boe z ∧ ContDiffAt ℝ ∞ C.bdv.bB6 z := by
    have hAz := hA.contDiffAt (hO.mem_nhds hz)
    have hcz := hc.contDiffAt (hO.mem_nhds hz)
    have hBz := hB.contDiffAt (hO.mem_nhds hz)
    have hdz := hd.contDiffAt (hO.mem_nhds hz)
    have hAc := hAz.comp z hp.contDiffAt
    have hcc := hcz.comp z hp.contDiffAt
    have hBc := hBz.comp z hp.contDiffAt
    have hdc := hdz.comp z hp.contDiffAt
    have hDA := (hAz.fderiv_right (m := ∞) (by simp)).comp z hp.contDiffAt
    have hDc := (hcz.fderiv_right (m := ∞) (by simp)).comp z hp.contDiffAt
    have hDB := (hBz.fderiv_right (m := ∞) (by simp)).comp z hp.contDiffAt
    have hDd := (hdz.fderiv_right (m := ∞) (by simp)).comp z hp.contDiffAt
    have hv (k : Fin 2) : ContDiffAt ℝ ∞
        (fun w : aW × E (3 * m) =>
          (EuclideanSpace.single k (1 : ℝ), ajH k.succ w.2)) z :=
      contDiffAt_const.prodMk ((ajH k.succ).contDiff.contDiffAt.comp z contDiffAt_snd)
    refine ⟨nWY.contDiffAt.comp z hAc, ?_, ?_, ?_⟩
    · change ContDiffAt ℝ ∞ (fun w =>
        (C.be5 (p w)).comp ((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3))) +
          ∑ k : Fin 2, (fderiv ℝ C.principal (p w)
            (EuclideanSpace.single k 1, ajH k.succ w.2) (q w) +
              fderiv ℝ C.be5 (p w)
                (EuclideanSpace.single k 1, ajH k.succ w.2)).comp
                  ((ajH k.succ).prodMap (ajH k.succ))) z
      apply ContDiffAt.add (hcc.clm_comp contDiffAt_const)
      apply ContDiffAt.sum
      intro k _
      exact (((hDA.clm_apply (hv k)).clm_apply hq.contDiffAt).add
        (hDc.clm_apply (hv k))).clm_comp contDiffAt_const
    · change ContDiffAt ℝ ∞ (fun w => ∑ j : Fin 3,
        ((ContinuousLinearMap.compL ℝ (E (3 * m)) (E m) ℝ).flip (ajH j)).comp
          ((C.boe (p w)).comp ((ajH j).prodMap (ajH j)))) z
      apply ContDiffAt.sum
      intro j _
      exact contDiffAt_const.clm_comp (hBc.clm_comp contDiffAt_const)
    · change ContDiffAt ℝ ∞ (fun w => (C.bB6 (p w)).comp (ajH (0 : Fin 3)) +
        ∑ k : Fin 2, (fderiv ℝ C.boe (p w)
          (EuclideanSpace.single k 1, ajH k.succ w.2) (q w) +
            fderiv ℝ C.bB6 (p w)
              (EuclideanSpace.single k 1, ajH k.succ w.2)).comp (ajH k.succ)) z
      apply ContDiffAt.add (hdc.clm_comp contDiffAt_const)
      apply ContDiffAt.sum
      intro k _
      exact (((hDB.clm_apply (hv k)).clm_apply hq.contDiffAt).add
        (hDd.clm_apply (hv k))).clm_comp contDiffAt_const
  exact ⟨fun z hz => (hall z hz).1.contDiffWithinAt,
    fun z hz => (hall z hz).2.1.contDiffWithinAt,
    fun z hz => (hall z hz).2.2.1.contDiffWithinAt,
    fun z hz => (hall z hz).2.2.2.contDiffWithinAt⟩
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section
namespace PoincareMT.q6
open abq ah8 aRH
  Poincare.Riemannian.aVo
local instance aeYD {E : Type*}
    [Qb E] [Qc ℝ E] :
    Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYE {E : Type*}
    [Qb E] [Qc ℝ E] :
    Qc ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem sTw
    {P E : Type*} [Qb P] [Qc ℝ P]
    [Qb E] [Qc ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : P → E) (v : Fin 2 → P → E) (x d : P)
    (hG : Qf ℝ G (u x)) (hu : Qf ℝ u x)
    (hv : ∀ i, Qf ℝ (v i) x)
    (hsym : ∀ a b, G (u x) a b = G (u x) b a) :
    fderiv ℝ (fun y => ∑ i : Fin 2, G (u y) (v i y) (v i y)) x d =
      (∑ i : Fin 2, fderiv ℝ G (u x) (fderiv ℝ u x d) (v i x) (v i x)) +
        2 * ∑ i : Fin 2, G (u x) (v i x) (fderiv ℝ (v i) x d) := by
  have hGu := hG.hasFDerivAt.comp x hu.hasFDerivAt
  have hq := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hGu.clm_apply (hv i).hasFDerivAt).clm_apply (hv i).hasFDerivAt)
  have hqd := hq.fderiv
  simp only [Function.comp_apply] at hqd
  rw [hqd]
  simp only [Fin.sum_univ_two, add_apply, coe_comp, Function.comp_apply, flip_apply]
  rw [hsym (fderiv ℝ (v 0) x d), hsym (fderiv ℝ (v 1) x d)]
  ring
theorem sTx
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : P → E) (v : Fin 2 → P → E)
    (lambda : P → ℝ) (x d : P) (w : E) (k : Fin 2) (alpha : ℝ)
    (hG : DifferentiableAt ℝ G (u x)) (hu : DifferentiableAt ℝ u x)
    (hv : ∀ i, DifferentiableAt ℝ (v i) x) (hl : DifferentiableAt ℝ lambda x)
    (bsA : 0 < lambda x) (hsym : ∀ a b, G (u x) a b = G (u x) b a)
    (hpos : ∀ a, 0 ≤ G (u x) a a) :
    let Q := fun y => ∑ i : Fin 2, G (u y) (v i y) (v i y)
    fderiv ℝ (fun y => 2 * alpha * (1 + Q y / lambda y) ^ (alpha - 1) *
      G (u y) (v k y) w) x d =
      (2 * alpha * (1 + Q x / lambda x) ^ (alpha - 1)) *
        (fderiv ℝ G (u x) (fderiv ℝ u x d) (v k x) w +
          G (u x) (fderiv ℝ (v k) x d) w +
          (alpha - 1) / (lambda x + Q x) *
            ((∑ i : Fin 2, fderiv ℝ G (u x) (fderiv ℝ u x d) (v i x) (v i x)) +
              2 * ∑ i : Fin 2, G (u x) (v i x) (fderiv ℝ (v i) x d) -
              Q x * fderiv ℝ lambda x d / lambda x) * G (u x) (v k x) w) := by
  let Q := fun y => ∑ i : Fin 2, G (u y) (v i y) (v i y)
  let a := fun y => 1 + Q y / lambda y
  have hQ : DifferentiableAt ℝ Q x := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun i _ => (((hG.comp x hu).clm_apply (hv i)).clm_apply (hv i)))
  have hlinv := (hasDerivAt_inv bsA.ne').comp_hasFDerivAt x hl.hasFDerivAt
  have haD := (hasFDerivAt_const (1 : ℝ) x).add (hQ.hasFDerivAt.mul hlinv)
  have ha : DifferentiableAt ℝ a x := by
    simpa only [a, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply] using! haD.differentiableAt
  have a3W : 0 ≤ Q x := Finset.sum_nonneg fun i _ => hpos _
  have hapos : 0 < a x := by dsimp [a]; positivity
  have akF : 0 < lambda x + Q x := add_pos_of_pos_of_nonneg bsA a3W
  have aiL := ha.hasFDerivAt.rpow_const (p := alpha - 1) (Or.inl hapos.ne')
  have hpair := ((hG.hasFDerivAt.comp x hu.hasFDerivAt).clm_apply
    (hv k).hasFDerivAt).clm_apply (hasFDerivAt_const w x)
  have aqc := ((aiL.const_mul (2 * alpha)).mul hpair).fderiv
  simp only [Function.comp_apply] at aqc
  have hp : a x ^ (alpha - 1 - 1) = a x ^ (alpha - 1) / a x := by
    rw [Real.rpow_sub hapos, Real.rpow_one]
  have kNd : fderiv ℝ a x d =
      (fderiv ℝ Q x d * lambda x - Q x * fderiv ℝ lambda x d) / lambda x ^ 2 := by
    have he : a = fun y => 1 + Q y * ((fun t : ℝ => t⁻¹) ∘ lambda) y := by
      funext y
      simp only [a, div_eq_mul_inv, Function.comp_apply]
    rw [he]
    change (fderiv ℝ ((fun _ : P => (1 : ℝ)) + Q * ((fun t : ℝ => t⁻¹) ∘ lambda)) x) d = _
    rw [haD.fderiv]
    simp only [add_apply, zero_add, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  dsimp only
  change fderiv ℝ ((fun y => 2 * alpha * a y ^ (alpha - 1)) *
    (fun y => G (u y) (v k y) w)) x d = _
  rw [aqc]
  simp only [add_apply, smul_apply, smul_eq_mul, coe_comp, Function.comp_apply,
    flip_apply, zero_apply, map_zero, zero_add]
  rw [hp, kNd, sTw G u v x d hG hu hv hsym]
  change _ = (2 * alpha * a x ^ (alpha - 1)) * _
  dsimp only [a, Q] at akF ⊢
  field_simp [bsA.ne', akF.ne']
  ring
theorem sTy
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : P →L[ℝ] E) (v : Fin 2 → P →L[ℝ] E)
    (lambda : P → ℝ) (x d : P) (w : E) (k : Fin 2) (alpha : ℝ)
    (hG : DifferentiableAt ℝ G (u x)) (hl : DifferentiableAt ℝ lambda x)
    (bsA : 0 < lambda x) (hsym : ∀ a b, G (u x) a b = G (u x) b a)
    (hpos : ∀ a, 0 ≤ G (u x) a a) :
    let Q := fun y => ∑ i : Fin 2, G (u y) (v i y) (v i y)
    fderiv ℝ (fun y => 2 * alpha * (1 + Q y / lambda y) ^ (alpha - 1) *
      G (u y) (v k y) w) x d =
      (2 * alpha * (1 + Q x / lambda x) ^ (alpha - 1)) *
        (fderiv ℝ G (u x) (u d) (v k x) w + G (u x) (v k d) w +
          (alpha - 1) / (lambda x + Q x) *
            ((∑ i : Fin 2, fderiv ℝ G (u x) (u d) (v i x) (v i x)) +
              2 * ∑ i : Fin 2, G (u x) (v i x) (v i d) -
              Q x * fderiv ℝ lambda x d / lambda x) * G (u x) (v k x) w) := by
  simpa only [ContinuousLinearMap.fderiv] using
    sTx G u (fun i => v i) lambda x d w k alpha
      hG u.differentiableAt (fun i => (v i).differentiableAt) hl bsA hsym hpos
theorem sTz
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (a : Fin n) (k i : Fin 2)
    (x : aW) (y : EuclideanSpace ℝ (Fin n))
    (v : Fin 2 → EuclideanSpace ℝ (Fin n))
    (H : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin n))
    (hy : y ∈ (extChartAt (𝓡 n) b).target) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let Q := ∑ j : Fin 2, G y (v j) (v j)
    fderiv ℝ (d3T g b alpha a k) (bB5.symm ((x, y), (v 0, v 1)))
      (bB5.symm ((EuclideanSpace.single i 1, v i), (H 0 i, H 1 i))) =
      (2 * alpha * (1 + Q / alG x) ^ (alpha - 1)) *
        (fderiv ℝ G y (v i) (v k) (EuclideanSpace.single a 1) +
          G y (H k i) (EuclideanSpace.single a 1) +
          (alpha - 1) / (alG x + Q) *
            ((∑ j : Fin 2, fderiv ℝ G y (v i) (v j) (v j)) +
              2 * ∑ j : Fin 2, G y (v j) (H j i) -
              Q * fderiv ℝ alG x (EuclideanSpace.single i 1) /
                alG x) *
            G y (v k) (EuclideanSpace.single a 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let P := EuclideanSpace ℝ (Fin ((2 + n) + (n + n)))
  let e : P ≃L[ℝ] ((aW × E) × (E × E)) := bB5
  let pp : P →L[ℝ] aW := (fst ℝ aW E).comp
    ((fst ℝ (aW × E) (E × E)).comp e.toContinuousLinearMap)
  let uu : P →L[ℝ] E := (snd ℝ aW E).comp
    ((fst ℝ (aW × E) (E × E)).comp e.toContinuousLinearMap)
  let vv : Fin 2 → P →L[ℝ] E := fun j =>
    (if j = 0 then fst ℝ E E else snd ℝ E E).comp
      ((snd ℝ (aW × E) (E × E)).comp e.toContinuousLinearMap)
  let z := e.symm ((x, y), (v 0, v 1))
  let d := e.symm ((EuclideanSpace.single i 1, v i), (H 0 i, H 1 i))
  let G := g.c7 (chartAt E b).symm
  have hpz : pp z = x := by simp [pp, z]
  have huz : uu z = y := by simp [uu, z]
  have hvz (j : Fin 2) : vv j z = v j := by fin_cases j <;> simp [vv, z]
  have hpd : pp d = EuclideanSpace.single i 1 := by simp [pp, d]
  have hud : uu d = v i := by simp [uu, d]
  have hvd (j : Fin 2) : vv j d = H j i := by fin_cases j <;> simp [vv, d]
  have hG : DifferentiableAt ℝ G (uu z) := by
    rw [huz]
    exact ((g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hy)).differentiableAt (by simp)
  have hpos (w : E) : 0 ≤ G (uu z) w w := by
    change 0 ≤ g.inner ((extChartAt (𝓡 n) b).symm (uu z))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (uu z) w)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (uu z) w)
    by_cases hw : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (uu z) w = 0
    · rw [hw]
      simp
    · exact (g.pos _ _ hw).le
  have aq3 : DifferentiableAt ℝ (alG ∘ pp) z :=
    (buW.1.differentiable (by simp) _).comp z pp.differentiableAt
  have aqc := sTy G uu vv
    (alG ∘ pp) z d (EuclideanSpace.single a 1) k alpha
    hG aq3
    (buW.2 _) (fun _ _ => g.symm _ _ _) hpos
  have hlD : fderiv ℝ (alG ∘ pp) z d =
      fderiv ℝ alG x (EuclideanSpace.single i 1) := by
    rw [fderiv_comp z (buW.1.differentiable (by simp) _)
      pp.differentiableAt, pp.fderiv, comp_apply, hpz, hpd]
  have hfun : d3T g b alpha a k = fun z =>
      2 * alpha * (1 + (∑ j : Fin 2, G (uu z) (vv j z) (vv j z)) /
        alG (pp z)) ^ (alpha - 1) *
          G (uu z) (vv k z) (EuclideanSpace.single a 1) := by
    funext z'
    unfold d3T
    rw [kM5]
    fin_cases k <;> simp [vv, pp, uu, G, e, E, Fin.sum_univ_two] <;> rfl
  rw [hfun]
  dsimp only at aqc
  simp only [Function.comp_apply, hpz, hlD] at aqc
  fin_cases k <;> simpa [G, E, z, d, e, uu, vv, Fin.sum_univ_two] using! aqc
theorem nWx
    {E : Type*} [Qb E] [Qc ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Gamma : E →L[ℝ] E →L[ℝ] E)
    (hs : ∀ v w, B v w = B w v) (ht : ∀ v w, Gamma v w = Gamma w v)
    (hc : ∀ v w z, DG v w z = B (Gamma v w) z + B w (Gamma v z)) (v w : E) :
    2 * DG v v w - DG w v v = 2 * B (Gamma v v) w := by
  rw [hc v v w, hc w v v, ht w v, hs (Gamma v w) v]
  ring
theorem sTA {n : ℕ}
    (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (DG : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (Gamma : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (hs : ∀ v w, B v w = B w v) (ht : ∀ v w, Gamma v w = Gamma w v)
    (hc : ∀ v w z, DG v w z = B (Gamma v w) z + B w (Gamma v z))
    (v : Fin 2 → Qa ℝ (Fin n))
    (H : Fin 2 → Fin 2 → Qa ℝ (Fin n))
    (lambda d c : ℝ) (dxJ : Fin 2 → ℝ) (w : Qa ℝ (Fin n)) :
    2 * (∑ i : Fin 2, (DG (v i) (v i) w + B (H i i) w + c / d *
      ((∑ j : Fin 2, DG (v i) (v j) (v j)) +
        2 * ∑ j : Fin 2, B (v j) (H j i) -
        (∑ j : Fin 2, B (v j) (v j)) * dxJ i / lambda) * B (v i) w)) -
      (∑ i : Fin 2, DG w (v i) (v i)) =
        2 * B ((∑ i : Fin 2, H i i) + c • crf B v H d -
          dMS Gamma B DG v lambda dxJ d c) w := by
  have h0 := nWx B DG Gamma hs ht hc (v 0) w
  have h1 := nWx B DG Gamma hs ht hc (v 1) w
  simp only [crf, dMS, Fin.sum_univ_two, map_add, map_sub,
    map_neg, map_smul, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  linear_combination h0 + h1
set_option maxHeartbeats 1200000 in
theorem bB4.sTt
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → EuclideanSpace ℝ (Fin n)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin n)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (S : aRJ g b alpha u V center R)
    (ha : 1 ≤ alpha) (ha' : alpha ≤ 3 / 2) :
    let B := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let Gamma := aaZ B
    ∀ᵐ x ∂volume.restrict (Metric.ball center (G.radius / 2)),
      let v := fun i => V i x
      let H := fun i j => G.k8 i j x
      let d := alG x + ∑ i : Fin 2, B (u x) (v i) (v i)
      (∑ i : Fin 2, H i i) + (alpha - 1) • crf (B (u x)) v H d =
        dMS (Gamma (u x)) (B (u x)) (fderiv ℝ B (u x)) v
          (alG x)
          (fun i => fderiv ℝ alG x (EuclideanSpace.single i 1)) d (alpha - 1) := by
  let B := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
  let Gamma := aaZ B
  filter_upwards [G.sTB S ha ha',
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxb
  have hxr : x ∈ Metric.closedBall center R := Metric.ball_subset_closedBall
    (Metric.ball_subset_ball ((half_le_self G.radius_pos.le).trans G.bgR.le) hxb)
  have hy := S.b9b hxr
  let v := fun i => V i x
  let H := fun i j => G.k8 i j x
  let Q := ∑ i : Fin 2, B (u x) (v i) (v i)
  let d := alG x + Q
  let dl := fun i => fderiv ℝ alG x (EuclideanSpace.single i 1)
  let T := (∑ i : Fin 2, H i i) + (alpha - 1) • crf (B (u x)) v H d -
    dMS (Gamma (u x)) (B (u x)) (fderiv ℝ B (u x)) v
      (alG x) dl d (alpha - 1)
  have hQ : 0 ≤ Q := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ g.inner ((extChartAt (𝓡 n) b).symm (u x))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (u x) (v i))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (u x) (v i))
    by_cases h : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (u x) (v i) = 0
    · rw [h]
      simp
    · exact (g.pos _ _ h).le
  have hp : 0 < alpha * (1 + Q / alG x) ^ (alpha - 1) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by
      have := div_nonneg hQ (buW.2 x).le
      linarith) _)
  have hcomp := cYl g b hy
  have hpair (a : Fin n) : B (u x) T (EuclideanSpace.single a 1) = 0 := by
    have he := hx a
    change (∑ i : Fin 2, fderiv ℝ (d3T g b alpha a i)
      (bB5.symm ((x, u x), (v 0, v 1)))
      (bB5.symm ((EuclideanSpace.single i 1, v i), (H 0 i, H 1 i)))) +
        S.bHV a x = 0 at he
    simp_rw [sTz g b alpha a _ _ x (u x) v H hy] at he
    have hid := sTA (B (u x)) (fderiv ℝ B (u x)) (Gamma (u x))
      (fun _ _ => g.symm _ _ _) (c7E g b (u x)) hcomp
      v H (alG x) d (alpha - 1) dl (EuclideanSpace.single a 1)
    have hz : (alpha * (1 + Q / alG x) ^ (alpha - 1)) *
        (2 * B (u x) T (EuclideanSpace.single a 1)) = 0 := by
      rw [← hid]
      dsimp only [aRJ.bHV, Q, d, dl, B, v] at he ⊢
      simp only [Fin.sum_univ_two] at he ⊢
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left hp.ne' |> fun h => by linarith
  have hT : T = 0 := by
    apply (g.aDh b hy).injective
    ext w
    have hw : (∑ a : Fin n, w a • EuclideanSpace.single a (1 : ℝ)) = w := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
    change B (u x) T w = (B (u x) 0) w
    rw [← hw]
    simp only [map_sum, map_smul, hpair, smul_zero, Finset.sum_const_zero, map_zero, zero_apply]
  exact sub_eq_zero.mp hT
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8 aRH
  Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
variable {n : ℕ} {M : Type u} [Qm M]
  [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXr : Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXs : Qc ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXt :
    Qb (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXu :
    Qc ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem sKQ
    {g : RiemannianMetric n M} {p : M} {u : aW → E}
    {V : Fin 2 → aW → E} {center : aW} {R r : ℝ}
    (S : aRJ g p 1 u V center R)
    (hsub : Metric.ball center r ⊆ Metric.ball center R)
    (hu : ∀ z ∈ Metric.closedBall center r, Qg ℝ 2 u z) :
    ∀ i, V i =ᵐ[volume.restrict (Metric.ball center r)]
      fun z => fderiv ℝ u z (e i) := by
  let O := Metric.ball center r
  let mu := volume.restrict O
  let : IsFiniteMeasure (volume.restrict (Metric.ball center R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hD (i : Fin 2) : ContinuousOn (fun z => fderiv ℝ u z (e i))
      (Metric.closedBall center r) := by
    intro z hz
    exact (((hu z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have huc : Qe ℝ 1 u O := fun z hz =>
    ((hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num)).contDiffWithinAt
  intro i
  have hcomp (a : Fin n) : (fun z => V i z a) =ᵐ[mu]
      fun z => (fderiv ℝ u z (e i)) a := by
    have alR : aaK i (fun z => (fderiv ℝ u z (e i)) a)
        (fun z => u z a) O := by
      intro phi hp hc hs
      have ht := enI Metric.isOpen_ball
        ((EuclideanSpace.proj a).contDiff.comp_contDiffOn huc) hp hc hs (e i)
      have hd (z : aW) (hz : z ∈ O) :
          fderiv ℝ (fun y => u y a) z (e i) = (fderiv ℝ u z (e i)) a := by
        exact congrArg (fun A : aW →L[ℝ] ℝ => A (e i))
          (((EuclideanSpace.proj a).hasFDerivAt.comp z
            ((huc.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
              (by norm_num)).hasFDerivAt).fderiv)
      have he : (∫ z in O, phi z * fderiv ℝ (fun y => u y a) z (e i)) =
          ∫ z in O, (fderiv ℝ u z (e i)) a * phi z := by
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz
        change phi z * fderiv ℝ (fun y => u y a) z (e i) = _
        rw [hd z hz, mul_comm]
      simp only [smul_eq_mul] at ht
      change (∫ z in O, phi z * fderiv ℝ (fun y => u y a) z (e i)) =
        -(∫ z in O, fderiv ℝ phi z (e i) * u z a) at ht
      rw [he] at ht
      simpa only [neg_neg, mul_comm, EuclideanSpace.basisFun_apply] using
        (congrArg Neg.neg ht).symm
    apply ((S.aUg i a).restrict Metric.isOpen_ball hsub).ae_eq
      Metric.isOpen_ball alR
    · have hI : IntegrableOn (fun z => V i z a) (Metric.ball center R) :=
        (EuclideanSpace.proj a : E →L[ℝ] ℝ).integrable_comp
          ((S.bgN i).integrable (by norm_num))
      exact (hI.mono_set hsub).locallyIntegrable
    · exact (((EuclideanSpace.proj a).continuous.comp_continuousOn (hD i)
        |>.integrableOn_compact (isCompact_closedBall center r)).mono_set
          Metric.ball_subset_closedBall).locallyIntegrable
  filter_upwards [ae_all_iff.mpr hcomp] with z hz
  exact PiLp.ext fun a => hz a
set_option maxHeartbeats 2200000 in
theorem nTB
    {g : RiemannianMetric n M} {p : M} {u : aW → E}
    {V : Fin 2 → aW → E} {center : aW} {R : ℝ}
    (S : aRJ g p 1 u V center R) (hs : Qg ℝ ∞ u center) :
    ∑ i : Fin 2, aco
      (aaZ (g.c7 (extChartAt (𝓡 n) p).symm)) u
      (fun y => fderiv ℝ u y (e i)) (e i) center = 0 := by
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let Gamma := aaZ G
  let W := fun i z => fderiv ℝ u z (e i)
  let tau := fun z => ∑ i : Fin 2, aco Gamma u (W i) (e i) z
  have iJ := (hs.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually
    (by norm_num)
  obtain ⟨r, hr, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (iJ.and (Metric.ball_mem_nhds center S.radius_pos))
  let O := Metric.ball center r
  have hu (z : aW) (hz : z ∈ Metric.closedBall center r) : Qg ℝ 2 u z :=
    (cQ hz).1
  have hsub : Metric.closedBall center r ⊆ Metric.ball center R := fun z hz => (cQ hz).2
  have hV := sKQ S (Metric.ball_subset_closedBall.trans hsub) hu
  have hrange (z : aW) (hz : z ∈ O) :=
    S.b9b (Metric.ball_subset_closedBall (hsub (Metric.ball_subset_closedBall hz)))
  have hG (z : aW) (hz : z ∈ O) : Qg ℝ ∞ G (u z) :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hrange z hz))
  have huc : Qe ℝ 2 u O := fun z hz =>
    (hu z (Metric.ball_subset_closedBall hz)).contDiffWithinAt
  have hW (i : Fin 2) : Qe ℝ 1 (W i) O :=
    (huc.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply contDiffOn_const
  have hpair (w : E) : G (u center) (tau center) w = 0 := by
    let F := fun i z => G (u z) (W i z) w
    let A := fun z => ∑ i : Fin 2, fderiv ℝ G (u z) w (W i z) (W i z)
    let T := fun z => 2 * (∑ i : Fin 2, fderiv ℝ (F i) z (e i)) - A z
    have hF (i : Fin 2) : Qe ℝ 1 (F i) O := by
      intro z hz
      exact ((((hG z hz).of_le (by simp)).comp z
        ((hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num))).clm_apply
          ((hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)) |>.clm_apply
            contDiffAt_const).contDiffWithinAt
    have hA : ContinuousOn A O := by
      apply continuousOn_finsetSum
      intro i _ z hz
      have hd : Qg ℝ 1 (fderiv ℝ G) (u z) :=
        (hG z hz).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
      have hu1 : ContDiffAt ℝ 1 u z := (hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num)
      have hWi := (hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      have hleft := ((hd.comp z hu1).clm_apply (contDiffAt_const (c := w))).clm_apply hWi
      have hc := hleft.clm_apply hWi
      exact hc.continuousAt.continuousWithinAt
    have hT : ContinuousOn T O :=
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (((hF i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
          continuousOn_const))).sub hA
    have hzero : T center = 0 := by
      apply jhw (μ := volume)
        Metric.isOpen_ball hT ?_ (Metric.mem_ball_self hr)
      intro psi hp hc hsupport
      let phi := fun z => psi z • w
      have jw : Qd ℝ ∞ phi := hp.smul contDiff_const
      have hpc : Qh phi := hc.smul_right
      have hps : tsupport phi ⊆ O := (tsupport_smul_subset_left psi (fun _ => w)).trans hsupport
      have kL := S.variation_zero phi jw hpc
        (hps.trans (Metric.ball_subset_closedBall.trans hsub))
      have hvi : (∫ z in O, a6l g p 1 u V phi z) = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at kL ⊢
        · exact kL
        all_goals
          intro z hz
          have hnot : z ∉ tsupport phi := fun hh => hz (by
            first | exact hps hh | exact (hps.trans (Metric.ball_subset_closedBall.trans hsub)) hh)
          simp [a6l, image_eq_zero_of_notMem_tsupport hnot,
            fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
      have alR : (∫ z in O,
          psi z * A z + 2 * ∑ i : Fin 2, F i z * fderiv ℝ psi z (e i)) = 0 := by
        rw [← hvi]
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hV] with z hz
        have hd := (hp.differentiable (by simp) z).hasFDerivAt.smul_const w
        simp only [a6l, sub_self, Real.rpow_zero, mul_one, one_mul,
          hz, phi, hd.fderiv, smul_apply, ContinuousLinearMap.smulRight_apply,
          map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply]
        simp only [A, F, G, W, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
          extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
        ring
      have hi (i : Fin 2) := kLl Metric.isOpen_ball (hF i) hp hc hsupport (e i)
      have hAi := enJ Metric.isOpen_ball hp.continuous hc hsupport hA
      have hFi (i : Fin 2) := enJ Metric.isOpen_ball
        (((hp.continuous_fderiv (by simp)).clm_apply continuous_const))
        (hc.fderiv_apply ℝ (e i)) ((tsupport_fderiv_apply_subset ℝ (e i)).trans hsupport)
        (hF i).continuousOn
      have hDi (i : Fin 2) := enJ Metric.isOpen_ball hp.continuous hc hsupport
        (((hF i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
          (continuousOn_const (c := e i)))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at alR
      · simp only [smul_eq_mul] at hi hAi hFi hDi ⊢
        have gmL (z : aW) : psi z * T z =
            2 * (psi z * fderiv ℝ (F 0) z (e 0) + psi z * fderiv ℝ (F 1) z (e 1)) -
              psi z * A z := by simp only [T, Fin.sum_univ_two]; ring
        have eIn : Integrable (fun z => psi z * fderiv ℝ (F 0) z (e 0) +
            psi z * fderiv ℝ (F 1) z (e 1)) := (hDi 0).add (hDi 1)
        have kLm : Integrable (fun z => 2 * (psi z * fderiv ℝ (F 0) z (e 0) +
            psi z * fderiv ℝ (F 1) z (e 1))) := eIn.const_mul 2
        simp_rw [gmL]
        rw [integral_sub kLm hAi,
          integral_const_mul, integral_add (hDi 0) (hDi 1), hi 0, hi 1]
        have heq (z : aW) : psi z * A z +
            2 * ∑ i : Fin 2, F i z * fderiv ℝ psi z (e i) =
            psi z * A z + 2 * (fderiv ℝ psi z (e 0) * F 0 z +
              fderiv ℝ psi z (e 1) * F 1 z) := by
          rw [Fin.sum_univ_two]
          ring
        simp_rw [heq] at alR
        have kLn : Integrable (fun z => fderiv ℝ psi z (e 0) * F 0 z +
            fderiv ℝ psi z (e 1) * F 1 z) := (hFi 0).add (hFi 1)
        have kLo : Integrable (fun z => 2 * (fderiv ℝ psi z (e 0) * F 0 z +
            fderiv ℝ psi z (e 1) * F 1 z)) := kLn.const_mul 2
        rw [integral_add hAi kLo,
          integral_const_mul, integral_add (hFi 0) (hFi 1)] at alR
        linarith
      · intro z hz
        have hn : z ∉ tsupport psi := fun h => hz (hsupport h)
        simp [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
    have hc0 : center ∈ O := Metric.mem_ball_self hr
    have hm := cYl g p (hrange center hc0)
    have hterm (i : Fin 2) :
        2 * fderiv ℝ (F i) center (e i) -
          fderiv ℝ G (u center) w (W i center) (W i center) =
        2 * G (u center) (aco Gamma u (W i) (e i) center) w := by
      have hh := enK hm ((hG center hc0).differentiableAt (by simp))
        (hs.differentiableAt (by simp))
        (((hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hc0)).differentiableAt (by norm_num))
        (differentiableAt_const w) (e i)
      change fderiv ℝ (F i) center (e i) = _ at hh
      rw [hh, hm w (W i center) (W i center)]
      have hsym : ∀ a b : E, G (u center) a b = G (u center) b a := fun a b => g.symm _ _ _
      rw [c7E g p (u center) w (W i center),
        hsym (Gamma (u center) (W i center) w) (W i center)]
      simp only [bp4]
      change 2 * (G (u center) (fderiv ℝ (W i) center (e i) +
        Gamma (u center) (W i center) (W i center)) w +
          G (u center) (W i center)
            (fderiv ℝ (fun _ : aW => w) center (e i) +
              Gamma (u center) (W i center) w)) -
        (G (u center) (W i center) (Gamma (u center) (W i center) w) +
          G (u center) (W i center) (Gamma (u center) (W i center) w)) = _
      rw [fderiv_const_apply, zero_apply, zero_add]
      dsimp only [W]
      ring
    have h0 := hterm 0
    have h1 := hterm 1
    change 2 * (∑ i : Fin 2, fderiv ℝ (F i) center (e i)) - A center = 0 at hzero
    simp only [A, Fin.sum_univ_two] at hzero
    change G (u center) (∑ i : Fin 2, aco Gamma u (W i) (e i) center) w = 0
    simp only [Fin.sum_univ_two, map_add, add_apply]
    linarith
  apply (g.aDh p
    (S.b9b (Metric.mem_closedBall_self S.radius_pos.le))).injective
  ext w
  simpa only [map_zero, zero_apply] using hpair w
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem sNS (oF : ContDiffBump (0 : ℝ))
    {E : Type*} [Qb E] [Qc ℝ E] [ProperSpace E] :
    Qh (fun x : E => oF (‖x‖ ^ 2)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) (oF.rOut + 1))
  intro x hx
  have hn : oF.rOut + 1 < ‖x‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hx
  apply oF.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [oF.rOut_pos]
theorem sNT (oF : ContDiffBump (0 : ℝ)) :
    Qd ℝ ∞ (fun x : Plane => 2 * deriv oF (‖x‖ ^ 2)) ∧
      Qh (fun x : Plane => 2 * deriv oF (‖x‖ ^ 2)) ∧
      Integrable (fun x : Plane => 2 * deriv oF (‖x‖ ^ 2)) ∧
      (∫ x : Plane, 2 * deriv oF (‖x‖ ^ 2)) = -2 * Real.pi := by
  have alb : Qd ℝ ∞ oF := oF.contDiff
  have kLX : Qd ℝ ∞ (deriv oF) := alb.deriv'
  have hs : Qd ℝ ∞ (fun x : Plane => 2 * deriv oF (‖x‖ ^ 2)) :=
    contDiff_const.mul (kLX.comp (contDiff_norm_sq ℝ))
  have hc : Qh (fun x : Plane => 2 * deriv oF (‖x‖ ^ 2)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (oF.rOut + 1))
    intro x hx
    have hn : oF.rOut + 1 < ‖x‖ := by
      simpa only [mem_closedBall_zero_iff, not_le] using hx
    have hts : ‖x‖ ^ 2 ∉ tsupport (oF : ℝ → ℝ) := by
      rw [oF.tsupport_eq, mem_closedBall_zero_iff]
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖), not_le]
      nlinarith [oF.rOut_pos]
    rw [deriv_of_notMem_tsupport hts, mul_zero]
  refine ⟨hs, hc, hs.continuous.integrable_of_hasCompactSupport hc, ?_⟩
  let Q : ℝ → ℝ := fun r => oF (r ^ 2)
  have hQ : Qd ℝ ∞ Q := oF.contDiff.comp (contDiff_id.pow 2)
  have hQc : Qh Q := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sNS oF (E := ℝ))
  have hdQ (r : ℝ) : deriv Q r = r * (2 * deriv oF (r ^ 2)) := by
    have h := ((alb.differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r
      ((hasDerivAt_id r).pow 2)
    convert! h.deriv using 1
    simp only [id_eq]
    ring
  have hrad : (∫ r in Ioi (0 : ℝ), r * (2 * deriv oF (r ^ 2))) = -1 := by
    simp_rw [← hdQ]
    rw [hQc.integral_Ioi_deriv_eq (hQ.of_le (by simp))]
    have c7N : oF 0 = 1 := oF.one_of_mem_closedBall (by simp [oF.rIn_pos.le])
    simp only [Q, zero_pow (by decide : (2 : ℕ) ≠ 0), c7N]
  rw [← Proofs.lT.gmc, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * (2 * deriv oF (p.1 ^ 2))) * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        Proofs.lT.amC, mul_one]
    _ = (∫ r in Ioi (0 : ℝ), r * (2 * deriv oF (r ^ 2))) *
        (∫ t in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * (2 * deriv oF (p.1 ^ 2))) * (1 : ℝ) ∂volume.prod volume) = _
      exact setIntegral_prod_mul (fun r : ℝ => r * (2 * deriv oF (r ^ 2)))
        (fun _ : ℝ => 1) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
    _ = -2 * Real.pi := by
      rw [hrad]
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
        smul_eq_mul, mul_one]
      ring
theorem sNU (oF : ContDiffBump (0 : ℝ)) :
    ∃ A J : Plane → ℝ, Qd ℝ ∞ J ∧
      (∀ x ≠ 0, A x = Real.log ‖x‖ + J x) ∧
      (∀ x, oF.rOut < ‖x‖ ^ 2 → A x = 0) ∧
      (∀ x ≠ 0, Qg ℝ ∞ A x) ∧
      (∀ x ≠ 0, ∀ v, fderiv ℝ A x v =
        (oF (‖x‖ ^ 2) / ‖x‖ ^ 2) * inner ℝ x v) := by
  let b : ℝ → ℝ := fun t => (oF t - 1) / (2 * t)
  have hb : Qd ℝ ∞ b := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [oF.eventuallyEq_one] with s hs
      simp [b, hs]
    · exact (oF.contDiff.contDiffAt.sub contDiffAt_const).div
        (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) ht)
  let B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s
  have kLY (t : ℝ) : HasDerivAt B (b t) t :=
    (hb.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hB : Qd ℝ ∞ B := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (kLY t).differentiableAt,
      (show deriv B = b from funext fun t => (kLY t).deriv) ▸ hb⟩
  let H : ℝ → ℝ := fun t => Real.log t / 2 + B t
  have hHd (t : ℝ) (ht : 0 < t) : HasDerivAt H (oF t / (2 * t)) t := by
    have h := ((Real.hasDerivAt_log ht.ne').div_const 2).add (kLY t)
    convert! h using 1
    dsimp [b]
    field_simp
    ring
  have hHs (t : ℝ) (ht : 0 < t) : Qg ℝ ∞ H t :=
    ((contDiffAt_id.log ht.ne').div_const 2).add hB.contDiffAt
  let A : Plane → ℝ := fun x => H (‖x‖ ^ 2) - H oF.rOut
  let J : Plane → ℝ := fun x => B (‖x‖ ^ 2) - H oF.rOut
  have hJ : Qd ℝ ∞ J := (hB.comp (contDiff_norm_sq ℝ)).sub contDiff_const
  have hAs (x : Plane) (hx : x ≠ 0) : Qg ℝ ∞ A x :=
    ((hHs (‖x‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hx))).comp x
      (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const
  have hAd (x : Plane) (hx : x ≠ 0) (v : Plane) :
      fderiv ℝ A x v = (oF (‖x‖ ^ 2) / ‖x‖ ^ 2) * inner ℝ x v := by
    have h := ((hHd (‖x‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hx))).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const (H oF.rOut)
    change HasFDerivAt A _ x at h
    rw [h.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  refine ⟨A, J, hJ, fun x hx => ?_, fun x hx => ?_, hAs, hAd⟩
  · dsimp [A, H, J]
    rw [Real.log_pow]
    ring
  · have hconst : ∀ t, oF.rOut ≤ t →
        deriv H t = 0 := by
      intro t htR
      rw [(hHd t (by linarith [oF.rOut_pos])).deriv]
      rw [oF.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith [oF.rOut_pos])]
        exact htR), zero_div]
    have heq := (convex_Ici oF.rOut).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hHd t (lt_of_lt_of_le oF.rOut_pos ht)).differentiableAt)
      (fun t ht => by rw [hconst t ht, norm_zero]) (self_mem_Ici (a := oF.rOut)) hx.le
    change H (‖x‖ ^ 2) - H oF.rOut = 0
    exact norm_le_zero_iff.mp (by simpa only [zero_mul] using heq)
theorem sNV
    (oF : ContDiffBump (0 : ℝ)) {A : Plane → ℝ}
    (hA : ∀ x ≠ 0, ∀ v, fderiv ℝ A x v =
      (oF (‖x‖ ^ 2) / ‖x‖ ^ 2) * inner ℝ x v)
    {x : Plane} (hx : x ≠ 0) :
    (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ A y
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 2 * deriv oF (‖x‖ ^ 2) := by
  let t := ‖x‖ ^ 2
  have ht : t ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have alb : Qd ℝ ∞ oF := oF.contDiff
  have hd (v : Plane) : fderiv ℝ (fun y => fderiv ℝ A y v) x v =
      (2 * (deriv oF t * t - oF t) / t ^ 2) * (inner ℝ x v) ^ 2 +
        (oF t / t) * ‖v‖ ^ 2 := by
    have heq : (fun y => fderiv ℝ A y v) =ᶠ[𝓝 x]
        (fun y => (oF (‖y‖ ^ 2) / ‖y‖ ^ 2) * inner ℝ y v) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact hA y hy v
    have h1 := (((alb.differentiable (by simp)) t).hasDerivAt.div
      (hasDerivAt_id t) ht).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Plane => inner ℝ y v) (innerSL ℝ v) x := by
      convert! (innerSL ℝ v).hasFDerivAt using 1
      ext y
      exact (real_inner_comm y v).symm
    have h := h1.mul h2
    change HasFDerivAt (fun y => (oF (‖y‖ ^ 2) / ‖y‖ ^ 2) * inner ℝ y v) _ x at h
    rw [heq.fderiv_eq, h.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, Function.comp_def, Pi.div_apply, id_eq, mul_one]
    dsimp only [t]
    ring
  simp only [Fin.sum_univ_two, hd, OrthonormalBasis.norm_eq_one, one_pow]
  have hs : (inner ℝ x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 +
      (inner ℝ x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2 = t := by
    simpa only [Fin.sum_univ_two, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_right x
  change _ = 2 * deriv oF t
  field_simp
  linear_combination 2 * (deriv oF t * t - oF t) * hs
theorem sNG
    (g : RiemannianMetric 2 aZ) (D : _root_.PoincareMT.aO g)
    (e : Ql Plane aZ)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (d7 : ∀ x ∈ e.source, ∀ v w : Plane,
      g.c7 e x v w = inner ℝ v w)
    (a : Plane) (ha : a ∈ e.source) :
    ∃ V C : aZ → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ C ∧
      (∫ p, C p ∂g.e6) = -2 * Real.pi ∧
      (∀ p ≠ e a, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ V p) ∧
      (∀ p ≠ e a, D.laplacian V p = C p) ∧
      ∃ J : Plane → ℝ, Qd ℝ ∞ J ∧
        ∀ x ∈ e.source, x ≠ a → V (e x) = Real.log ‖x - a‖ + J (x - a) := by
  classical
  obtain ⟨r, hr, aQe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds ha)
  let oF : ContDiffBump (0 : ℝ) :=
    ⟨r ^ 2 / 2, r ^ 2, half_pos (sq_pos_of_pos hr), half_lt_self (sq_pos_of_pos hr)⟩
  obtain ⟨A, J, hJ, hlog, a5e, hAs, hAd⟩ := sNU oF
  obtain ⟨hCs, _, _, enT⟩ := sNT oF
  let A0 : Plane → ℝ := fun x => A (x - a)
  let C0 : Plane → ℝ := fun x => 2 * deriv oF (‖x - a‖ ^ 2)
  have nUy (x : Plane) (hx : x ∉ Metric.closedBall a r) : A0 x = 0 := by
    have hn : r < ‖x - a‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    exact a5e (x - a) (by change r ^ 2 < ‖x - a‖ ^ 2; nlinarith)
  have kLZ (x : Plane) (hx : x ∉ Metric.closedBall a r) : C0 x = 0 := by
    have hn : r < ‖x - a‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    have hts : ‖x - a‖ ^ 2 ∉ tsupport (oF : ℝ → ℝ) := by
      rw [oF.tsupport_eq, mem_closedBall_zero_iff]
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x - a‖), not_le]
      change r ^ 2 < ‖x - a‖ ^ 2
      nlinarith
    exact mul_eq_zero_of_right 2 (deriv_of_notMem_tsupport hts)
  have nUz : tsupport A0 ⊆ Metric.closedBall a r :=
    closure_minimal (by intro x hx; by_contra hn; exact hx (nUy x hn))
      Metric.isClosed_closedBall
  have sNW : tsupport C0 ⊆ Metric.closedBall a r :=
    closure_minimal (by intro x hx; by_contra hn; exact hx (kLZ x hn))
      Metric.isClosed_closedBall
  have gmZ : Qh A0 := HasCompactSupport.intro (isCompact_closedBall a r) nUy
  have sNX : Qh C0 := HasCompactSupport.intro (isCompact_closedBall a r) kLZ
  have sNY : Qd ℝ ∞ C0 := hCs.comp (contDiff_id.sub contDiff_const)
  let V := crg e.symm A0
  let C := crg e.symm C0
  have hC : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ C :=
    nUA e.symm hei sNY sNX (sNW.trans aQe)
  have cGu (p : aZ) (hp : p ∉ e.target) : p ∉ tsupport V := by
    intro h
    obtain ⟨x, hx, hxp⟩ := jhO e.symm gmZ
      (nUz.trans aQe) h
    exact hp (hxp ▸ e.map_source (aQe (nUz hx)))
  have hVc (x : Plane) (hx : x ∈ e.source) : V (e x) = A0 x := by
    change crg e.symm A0 (e x) = A0 x
    rw [gm0 e.symm A0 (e.map_source hx), e.left_inv hx]
  have hCc (x : Plane) (hx : x ∈ e.source) : C (e x) = C0 x := by
    change crg e.symm C0 (e x) = C0 x
    rw [gm0 e.symm C0 (e.map_source hx), e.left_inv hx]
  have hV (p : aZ) (hp : p ≠ e a) :
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ V p := by
    by_cases hpe : p ∈ e.target
    · have hpa : e.symm p - a ≠ 0 := by
        intro h
        exact hp ((e.right_inv hpe).symm.trans (congrArg e (sub_eq_zero.mp h)))
      have hs : Qg ℝ ∞ A0 (e.symm p) :=
        (hAs _ hpa).comp (e.symm p)
          (show ContDiffAt ℝ ∞ (fun x : Plane => x - a) (e.symm p) from
            contDiffAt_id.sub contDiffAt_const)
      apply ((contMDiffAt_iff_contDiffAt.mpr hs).comp p
        (hei.contMDiffAt (e.open_target.mem_nhds hpe))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hpe] with q hq
      exact gm0 e.symm A0 hq
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (cGu p hpe))
  have hden (x : Plane) (hx : x ∈ e.source) : g.zR e x = 1 := by
    unfold RiemannianMetric.zR
    have hm : (Matrix.of fun i j : Fin 2 => g.inner (e x)
        (mfderiv (𝓡 2) (𝓡 2) e x (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 2) e x (EuclideanSpace.basisFun (Fin 2) ℝ j))) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      change g.c7 e x _ _ = _
      rw [d7 x hx]
      simpa only [Matrix.one_apply] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j
    rw [hm]
    simp
  have hint : (∫ p, C p ∂g.e6) = -2 * Real.pi := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
      (fun p hp => by simp [C, crg, hp])]
    rw [g.dki e he hei hC.continuous.continuousOn]
    calc
      _ = ∫ x in e.source, C0 x := setIntegral_congr_fun e.open_source.measurableSet
        (fun x hx => by rw [hCc x hx, hden x hx, mul_one])
      _ = ∫ x, C0 x := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => kLZ x (fun hn => hx (aQe hn)))
      _ = -2 * Real.pi := by
        exact (integral_sub_right_eq_self
          (fun z : Plane => 2 * deriv oF (‖z‖ ^ 2)) a).trans enT
  let G := RiemannianMetric.aFI 2
  let DE : _root_.PoincareMT.aO G := G.a6k
  have sNZ (x : Plane) (hx : x ≠ 0) : DE.laplacian A x = 2 * deriv oF (‖x‖ ^ 2) := by
    rw [DE.nR1 (hAs x hx)]
    rw [← sNV oF hAd hx]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_clm_apply (((hAs x hx).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)) (differentiableAt_const _)]
    simp
  have hshift (x : Plane) : HasFDerivAt (fun y : Plane => y - a)
      (ContinuousLinearMap.id ℝ Plane) x := (hasFDerivAt_id x).sub_const a
  have sN0 (x : Plane) (hx : x ≠ a) : DE.laplacian A0 x = C0 x := by
    have h := DE.b89 DE
      (show ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y : Plane => y - a) x from
        contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const))
      (Eventually.of_forall (fun y => by
        rw [mfderiv_eq_fderiv, (hshift y).fderiv]
        exact ⟨ContinuousLinearEquiv.refl ℝ Plane, rfl⟩))
      (Eventually.of_forall (fun y v w => by
        rw [mfderiv_eq_fderiv, (hshift y).fderiv]
        rfl)) (contMDiffAt_iff_contDiffAt.mpr (hAs (x - a) (sub_ne_zero.mpr hx)))
    exact h.trans (sNZ (x - a) (sub_ne_zero.mpr hx))
  have ab7 (p : aZ) (hp : p ≠ e a) : D.laplacian V p = C p := by
    by_cases hpe : p ∈ e.target
    · let x := e.symm p
      have hx : x ∈ e.source := e.map_target hpe
      have hxa : x ≠ a := by
        intro h
        exact hp ((e.right_inv hpe).symm.trans (congrArg e h))
      have hdiff : e.MDifferentiable (𝓡 2) (𝓡 2) :=
        ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
      have h := DE.b89 D
        (he.contMDiffAt (e.open_source.mem_nhds hx))
        (by filter_upwards [e.open_source.mem_nhds hx] with y hy; exact ⟨hdiff.mfderiv hy, rfl⟩)
        (by filter_upwards [e.open_source.mem_nhds hx] with y hy; intro v w;
            exact (d7 y hy v w).symm)
        (hV (e x) (by rwa [e.right_inv hpe]))
      have heq : V ∘ e =ᶠ[𝓝 x] A0 := by
        filter_upwards [e.open_source.mem_nhds hx] with y hy
        exact hVc y hy
      rw [DE.aUf heq, sN0 x hxa] at h
      rw [← e.right_inv hpe, hCc x hx]
      exact h.symm
    · rw [D.dML (cGu p hpe)]
      simp [C, crg, hpe]
  refine ⟨V, C, hC, hint, hV, ab7, J, hJ, ?_⟩
  intro x hx hxa
  rw [hVc x hx]
  exact hlog (x - a) (sub_ne_zero.mpr hxa)
end PoincareMT.q6
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zQW
    {A : E2 × Real → E2} {q : E2}
    (hA : Qf Real A (q, 0))
    (hi : Injective (fderiv Real (fun x => A (x, 0)) q)) :
    Bijective (fderiv Real (fun z : E2 × Real => (A z, z.2)) (q, 0)) := by
  have hd := hA.hasFDerivAt.prodMk (hasFDerivAt_snd (p := (q, (0 : Real))))
  have hsp := hA.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := Real) q (0 : Real))
  simp only [Function.comp_def] at hsp
  have hinj : Injective (fderiv Real (fun z : E2 × Real => (A z, z.2)) (q, 0)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    rw [hd.fderiv] at hu
    have ht : u.2 = 0 := congrArg Prod.snd hu
    have hx : fderiv Real A (q, 0) u = 0 := congrArg Prod.fst hu
    have hu0 : u = (u.1, 0) := Prod.ext rfl ht
    have hs : fderiv Real (fun x => A (x, 0)) q u.1 = 0 := by
      rw [hsp.fderiv]
      change fderiv Real A (q, 0) (u.1, 0) = 0
      rwa [← hu0]
    have fO : u.1 = 0 := hi (hs.trans (map_zero _).symm)
    exact Prod.ext fO ht
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem zQX
    (C : Qi 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
    (hCs : sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ C.source)
    (h : E3 →L[Real] Real) (c : Real)
    (T : Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hTs : sphere (0 : E2) 1 ⊆ T.source)
    (bUC : ∀ x ∈ sphere (0 : E2) 1, T x = x)
    (hTh : ∀ x ∈ T.source, h (C (x, 0)) = c + ‖T x‖ - 1) :
    ∃ D : Qi 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞,
      sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ D.source ∧
      D.target ⊆ C.target ∧
      (∀ q ∈ sphere (0 : E2) 1, D (q, 0) = C (q, 0)) ∧
      ∀ z ∈ D.source, h (D z) = c + ‖z.1‖ - 1 ∧
        (C.symm (D z)).2 = z.2 := by
  let U := C.source ∩ {z : E2 × Real | z.1 ∈ T.source ∧ T z.1 ≠ 0 ∧
    0 < 1 + h (C z) - c}
  have hU : IsOpen U := by
    have b9L : IsOpen (T.source ∩ T ⁻¹' ({0}ᶜ : Set E2)) :=
      T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source
        isClosed_singleton.isOpen_compl
    have hCopen : IsOpen (C.source ∩ {z | 0 < 1 + h (C z) - c}) :=
      ((contDiffOn_const.add (h.contDiff.comp_contDiffOn
        C.contMDiffOn_toFun.contDiffOn)).sub contDiffOn_const).continuousOn.isOpen_inter_preimage
          C.open_source isOpen_Ioi
    convert hCopen.inter (b9L.preimage continuous_fst) using 1
    ext z
    simp only [U, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff,
      mem_singleton_iff]
    tauto
  have hKU : sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ U := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    have ht0 : t = 0 := ht
    subst t
    refine ⟨hCs ⟨hq, rfl⟩, hTs hq, ?_, ?_⟩
    · rw [bUC q hq]
      exact ne_zero_of_mem_unit_sphere ⟨q, hq⟩
    · rw [hTh q (hTs hq), bUC q hq, mem_sphere_zero_iff_norm.mp hq]
      linarith
  let A : E2 × Real → E2 := fun z => ((1 + h (C z) - c) / ‖T z.1‖) • T z.1
  let B : E2 × Real → E2 × Real := fun z => (A z, z.2)
  have hA : Qe Real ∞ A U := by
    intro z hz
    have hCz := C.contMDiffOn_toFun.contDiffOn.contDiffAt (C.open_source.mem_nhds hz.1)
    have hTz := T.contMDiffOn_toFun.contDiffOn.contDiffAt (T.open_source.mem_nhds hz.2.1)
    have eAB := hTz.comp z contDiffAt_fst
    exact ((((contDiffAt_const.add (h.contDiff.contDiffAt.comp z hCz)).sub
      contDiffAt_const).div ((contDiffAt_norm Real hz.2.2.1).comp z eAB)
        (norm_ne_zero_iff.mpr hz.2.2.1)).smul eAB).contDiffWithinAt
  have hB : Qe Real ∞ B U := hA.prodMk contDiffOn_snd
  have a5e (x : E2) (hx : x ∈ T.source) (hTx : T x ≠ 0) : A (x, 0) = T x := by
    dsimp only [A]
    rw [hTh x hx, show 1 + (c + ‖T x‖ - 1) - c = ‖T x‖ by ring,
      div_self (norm_ne_zero_iff.mpr hTx), one_smul]
  have fZW (z : E2 × Real) (hz : z ∈ sphere (0 : E2) 1 ×ˢ ({0} : Set Real)) : B z = z := by
    rcases z with ⟨q, t⟩
    have ht : t = 0 := hz.2
    subst t
    exact Prod.ext ((a5e q (hTs hz.1) (hKU hz).2.2.1).trans (bUC q hz.1)) rfl
  have hder (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      Bijective (fderiv Real B (q, 0)) := by
    have hqU : (q, (0 : Real)) ∈ U := hKU ⟨hq, rfl⟩
    have zQY : (fun x => A (x, 0)) =ᶠ[𝓝 q] T := by
      have zQZ : ∀ᶠ x in 𝓝 q, T x ≠ 0 :=
        (T.toOpenPartialHomeomorph.continuousAt (hTs hq))
          (isClosed_singleton.isOpen_compl.mem_nhds hqU.2.2.1)
      filter_upwards [T.open_source.mem_nhds (hTs hq), zQZ] with x hx hn
      exact a5e x hx hn
    have iJi := T.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hTs hq)
    have hTi : Injective (fderiv Real (fun x => A (x, 0)) q) := by
      rw [zQY.fderiv_eq]
      have hh : Injective (mfderiv (𝓡 2) (𝓡 2) T q) :=
        (iJi.mfderivToContinuousLinearEquiv (by simp)).injective
      simpa only [mfderiv_eq_fderiv, TangentSpace] using hh
    exact zQW
      ((hA.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)) hTi
  have hK : Qj (sphere (0 : E2) 1 ×ˢ ({0} : Set Real)) :=
    (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨B₀, hB₀, _, qyk⟩ := Poincare.acI.Interior.cYK hK hU hKU hB
  have hlocal (z : E2 × Real) (hz : z ∈ sphere (0 : E2) 1 ×ˢ ({0} : Set Real)) :
      IsLocalDiffeomorphAt 𝓘(Real, E2 × Real) 𝓘(Real, E2 × Real) ∞ B z := by
    have hb : Bijective (fderiv Real B₀ z) := by
      rw [(qyk z hz).fderiv_eq]
      have heq : z = (z.1, 0) := Prod.ext rfl hz.2
      rw [heq]
      exact hder z.1 hz.1
    exact (gOp hB₀ hb).congr_of_eventuallyEq
      (qyk z hz).symm
  obtain ⟨n, hn, _, hnB, hns, iI4⟩ := Poincare.c0q
    hK (show InjOn B (sphere (0 : E2) 1 ×ˢ ({0} : Set Real)) by
      intro x hx y hy heq
      rwa [fZW x hx, fZW y hy] at heq) hlocal
  let N : Qi 𝓘(Real, E2 × Real) 𝓘(Real, E2 × Real)
      (E2 × Real) (E2 × Real) ∞ :=
    { n.restrOpen U hU with
      contMDiffOn_toFun := hns.mono inter_subset_left
      contMDiffOn_invFun := iI4.mono inter_subset_left }
  have hNK : sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ N.source := fun z hz => ⟨hn hz, hKU hz⟩
  have hNB (z : E2 × Real) (hz : z ∈ N.source) : N z = B z := hnB hz.1
  have efa (z : E2 × Real) (hz : z ∈ sphere (0 : E2) 1 ×ˢ ({0} : Set Real)) : N z = z :=
    (hNB z (hNK hz)).trans (fZW z hz)
  have hNt (z : E2 × Real) (hz : z ∈ N.source) : (N z).2 = z.2 := by
    have hh : (N z).2 = (B z).2 := congrArg Prod.snd (hNB z hz)
    exact hh
  let D := N.symm.trans C
  have hDs : D.source = N.target := by
    apply inter_eq_left.mpr
    intro z hz
    exact (N.map_target hz).2.1
  have iJj (z : E2 × Real) : D z = C (N.symm z) := rfl
  refine ⟨D, ?_, fun _ hz => hz.1, ?_, ?_⟩
  · intro z hz
    rw [hDs]
    exact efa z hz ▸ N.map_source (hNK hz)
  · intro q hq
    rw [iJj]
    congr 1
    have heq := N.left_inv (hNK (show (q, (0 : Real)) ∈
      sphere (0 : E2) 1 ×ˢ ({0} : Set Real) from ⟨hq, rfl⟩))
    rwa [efa (q, 0) ⟨hq, rfl⟩] at heq
  · intro z hz
    rw [hDs] at hz
    have hi : N.symm z ∈ N.source := N.map_target hz
    have wL : C.symm (D z) = N.symm z := C.left_inv hi.2.1
    have emR : N (N.symm z) = z := N.right_inv hz
    have hnorm : ‖(N (N.symm z)).1‖ = 1 + h (C (N.symm z)) - c := by
      rw [hNB (N.symm z) hi]
      change ‖((1 + h (C (N.symm z)) - c) / ‖T (N.symm z).1‖) • T (N.symm z).1‖ = _
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hi.2.2.2.2 (norm_pos_iff.mpr hi.2.2.2.1)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hi.2.2.2.1)]
    rw [emR] at hnorm
    refine ⟨?_, ?_⟩
    · rw [iJj]
      linarith
    · rw [wL]
      exact (hNt _ hi).symm.trans (congrArg Prod.snd emR)
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Ql E2 S2}
theorem zQw
    (data : ayn M P p e) (i : Fin 3) :
    ∃ c : Real, (c = data.ends.adT ∨ c = data.ends.adM) ∧
      ∃ D : Qi 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞,
        sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ D.source ∧
        (∀ q ∈ sphere (0 : E2) 1,
          D (q, 0) = data.toalJ.aa7 (data.am9 i q)) ∧
        (∀ y ∈ D.target, bYp
          (data.toalJ.aa7.symm y) ∈ (data.am9 i).target) ∧
        ∀ z ∈ D.source,
          inner Real (M.v : E3) (D z) = c + ‖z.1‖ - 1 ∧
          ‖data.toalJ.aa7.symm (D z)‖ = 1 + z.2 := by
  obtain ⟨c, hc, T, hTs, _, bUC, _, hTh⟩ := zNJ data i
  let R := iJd (data.am9 i) (data.dWl i)
    (data.eeU i)
  let C := R.trans data.toalJ.aa7.toPartialDiffeomorph
  have hCs : sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ C.source := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨data.cvS i (sphere_subset_closedBall hq), by norm_num⟩, mem_univ _⟩
  have bWl (x : E2) : C (x, 0) =
      data.toalJ.aa7 (data.am9 i x) := by
    change data.toalJ.aa7
      ((1 + (0 : Real)) • (data.am9 i x : E3)) = _
    simp only [add_zero, one_smul]
  obtain ⟨D, hDs, hDt, hDq, hDh⟩ := zQX C hCs
    (innerSL Real (M.v : E3)) c T hTs bUC (fun x hx => by
      rw [bWl]
      exact hTh x hx)
  refine ⟨c, hc, D, hDs, (fun q hq => (hDq q hq).trans (bWl q)), ?_, ?_⟩
  · intro y hy
    exact (hDt hy).2.2
  · intro z hz
    refine ⟨(hDh z hz).1, ?_⟩
    have heq := (hDh z hz).2
    change ‖data.toalJ.aa7.symm (D z)‖ - 1 = z.2 at heq
    linarith
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
open Poincare.Geometry.Euclidean akl.Terminal.Reflection
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
@[simp] theorem j7O (x : E2) (z : Real) :
    Rz (Saddle.toE3 x z) = Saddle.toE3 x (-z) := rfl
@[simp] theorem toE2_Rz (y : E3) : Saddle.toE2 (Rz y) = Saddle.toE2 y := rfl
variable {f : S2 → E3} {p : S2}
    (s : cvT f p)
    (s' : cvT s.reduction.bjG p)
    (hv : s'.reduction.v = s.reduction.v)
    (hg : s'.leaf = arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) ∘ s.leaf)
    (he : s'.chart = bGL s.chart)
    (d : ahp.alJ s'.reduction s'.path p s'.chart)
    (A : adw.axt (s.reduction.v : E3) s.leaf
      ((fun q => inner Real (s.reduction.v : E3) (s.reduction.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0}) s.path.core)
    (hl : A.adT = -d.ends.adM) (hu : A.adM = -d.ends.adT)
    (L : d.ends.a67 ≃ A.a67)
local notation "G" => iIY s s' hv hg he d A hl hu L
theorem qwt (y : E3) :
    (G).flatten y = Rz (d.flatten
      (arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) y)) := by
  simp only [alJ.flatten, iIY, Diffeomorph.coe_trans,
    comp_apply, cF9, ahp.alJ.flatten]
theorem j7N (q : S2) :
    (G).flatten (s.leaf q) = Rz (d.flatten (s'.leaf q)) := by
  rw [qwt]
  exact congrArg (fun y => Rz (d.flatten y)) (congrFun hg q).symm
theorem qwu (y : E3) :
    (G).aa7 y = arS
      (mem_sphere_zero_iff_norm.mp s.reduction.v.property) (d.aa7 y) := by
  simp only [alJ.aa7, iIY, Diffeomorph.coe_trans,
    comp_apply, cvY, ahp.alJ.aa7]
theorem j7P (y : E3) :
    (G).flatten ((G).aa7 y) = Rz (d.flatten (d.aa7 y)) := by
  rw [qwt, qwu,
    cF9]
alias qwt_filledModel := j7P
theorem j7L (z : Real) : z ∈ (G).I ↔ -z ∈ d.I := by
  change (A.adT ≤ z ∧ z ≤ A.adM) ↔
    (d.ends.adT ≤ -z ∧ -z ≤ d.ends.adM)
  rw [hl, hu]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem qwv :
    (G).flatten '' range s.leaf = Rz '' (d.flatten '' range s'.leaf) := by
  rw [← image_univ, ← image_univ, image_image, image_image, image_image]
  apply image_congr
  intro q _
  exact j7N s s' hv hg he d A hl hu L q
theorem qww :
    (G).flatten '' ((G).aa7 '' sphere (0 : E3) 1) =
      Rz '' (d.flatten '' (d.aa7 '' sphere (0 : E3) 1)) := by
  simp only [image_image]
  apply image_congr
  intro y _
  exact j7P s s' hv hg he d A hl hu L y
theorem qwl (z : Real) : (G).A z = d.A (-z) := by
  ext x
  change Saddle.toE3 x z ∈ (G).flatten '' range s.leaf ↔ _
  rw [qwv]
  constructor
  · rintro ⟨y, hy, heq⟩
    change Saddle.toE3 x (-z) ∈ d.flatten '' range s'.leaf
    rw [← j7O, ← heq, cvY]
    exact hy
  · intro hx
    exact ⟨Saddle.toE3 x (-z), hx, by simp⟩
theorem qwm (z : Real) : (G).B z = d.B (-z) := by
  ext x
  change Saddle.toE3 x z ∈ (G).flatten '' ((G).aa7 '' sphere (0 : E3) 1) ↔ _
  rw [qww]
  constructor
  · rintro ⟨y, hy, heq⟩
    change Saddle.toE3 x (-z) ∈ d.flatten '' (d.aa7 '' sphere (0 : E3) 1)
    rw [← j7O, ← heq, cvY]
    exact hy
  · intro hx
    exact ⟨Saddle.toE3 x (-z), hx, by simp⟩
theorem qwn
    (adJ : ∀ i, aQL A (L i) = ahp.aQL d.ends i)
    (i : Fin 3) : (G).C i = Rz '' d.C i := by
  change ((G).flatten ∘ s.leaf) '' aQL A (L (d.labels i)) = _
  rw [adJ]
  change _ = Rz '' ((d.flatten ∘ s'.leaf) '' ahp.aQL d.ends (d.labels i))
  rw [image_image]
  apply image_congr
  intro q _
  exact j7N s s' hv hg he d A hl hu L q
theorem qwx (i : Fin 3) : (G).a8e i = d.a8e i := by
  have hset : {q : S2 | inner Real (s.reduction.v : E3) ((G).aa7 q) ∉ (G).I} =
      {q : S2 | inner Real (s'.reduction.v : E3) (d.aa7 q) ∉ d.I} := by
    ext q
    rw [mem_ofPred_eq, mem_ofPred_eq, j7L, qwu,
      aWU, neg_neg, hv]
  change closure (connectedComponentIn _ (d.aZa i)) =
    closure (connectedComponentIn _ (d.aZa i))
  rw [hset]
theorem qwp (i : Fin 3) : (G).awq i = Rz '' d.awq i := by
  change (fun q : S2 => (G).flatten ((G).aa7 q)) '' (G).a8e i = _
  rw [qwx]
  change _ = Rz '' ((fun q : S2 => d.flatten (d.aa7 q)) '' d.a8e i)
  rw [image_image]
  apply image_congr
  intro q _
  exact j7P s s' hv hg he d A hl hu L q
private theorem iI0 (I J : Set Real) (F H : Real → Set E2)
    (hI : ∀ z, z ∈ I ↔ -z ∈ J) (hF : ∀ z, F z = H (-z)) :
    (⋃ z ∈ I, Saddle.slice (F z) z) = Rz '' (⋃ z ∈ J, Saddle.slice (H z) z) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp hy
    refine ⟨Rz y, mem_iUnion₂.mpr ⟨-z, (hI z).mp hz, ?_⟩, cvY y⟩
    change Saddle.toE2 (Rz y) ∈ H (-z) ∧ Rz y 2 = -z
    change Saddle.toE2 y ∈ F z ∧ y 2 = z at hy
    exact ⟨by simpa only [← hF z, toE2_Rz] using hy.1, by simp [hy.2]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨-z, (hI (-z)).mpr (by simpa using hz), ?_⟩
    change Saddle.toE2 (Rz x) ∈ F (-z) ∧ Rz x 2 = -z
    change Saddle.toE2 x ∈ H z ∧ x 2 = z at hx
    exact ⟨by simpa only [hF, neg_neg, toE2_Rz] using hx.1, by simp [hx.2]⟩
theorem qwo : (G).aKX = Rz '' d.aKX := by
  exact iI0 _ _ _ _ (j7L s s' hv hg he d A hl hu L)
    (qwl s s' hv hg he d A hl hu L)
theorem qwq : (G).aqh = Rz '' d.aqh := by
  exact iI0 _ _ _ _ (j7L s s' hv hg he d A hl hu L)
    (qwm s s' hv hg he d A hl hu L)
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Ql E2 S2}
theorem zBM
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {a ε : Real} (hε : 0 < ε) (aby : 8 * d.r < a)
    (hsource : agC a ⊆ e.source)
    (R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hR : ∀ x ∈ agC a, R x = Saddle.toE2 (d.frame (g (e x))))
    (z8 : ∀ x ∈ agC a, ∀ t ∈ Icc (-ε) ε,
      (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈ d.frame '' range g ↔
        -x 0 ^ 2 + x 1 ^ 2 = t) ∧
      (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈
        d.frame '' (d.aa7 '' sphere (0 : E3) 1) ↔ -x 0 ^ 2 + x 1 ^ 2 = t)) :
    ∃ δ : Real, 0 < δ ∧ δ ≤ d.delta ∧ δ < d.eta ∧
      ∃ N : Set E2, IsOpen N ∧ Qj (closure N) ∧
        ∃ Q : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
          Qd Real ∞ (fun z : Real × E2 => Q z.1 z.2) ∧
          Qd Real ∞ (fun z : Real × E2 => (Q z.1).symm z.2) ∧
          (∀ t, ∀ x ∈ agC a, -x 0 ^ 2 + x 1 ^ 2 = t →
            Q t x = Saddle.toE2 (d.flatten (g (e x)))) ∧
          (∀ x ∈ agC a, ∀ t ∈ Icc (-δ) δ,
            (Q t x ∈ d.A (inner Real (M.v : E3) (g p) + t) ↔
              -x 0 ^ 2 + x 1 ^ 2 = t) ∧
            (Q t x ∈ d.B (inner Real (M.v : E3) (g p) + t) ↔
              -x 0 ^ 2 + x 1 ^ 2 = t)) ∧
          (∀ t ∈ Icc (-δ) δ, closure N ⊆ Q t '' aiU (4 * d.r)) ∧
          (∀ t ∈ Icc (-δ) δ,
            d.A (inner Real (M.v : E3) (g p) + t) ∩ closure N =
              d.B (inner Real (M.v : E3) (g p) + t) ∩ closure N) ∧
          (∀ t ∈ Icc (-δ) δ,
            d.A (inner Real (M.v : E3) (g p) + t) \ closure N =
              d.A (inner Real (M.v : E3) (g p)) \ closure N) ∧
          ∀ t ∈ Icc (-δ) δ, ∀ x ∈ agC d.r,
            -x 0 ^ 2 + x 1 ^ 2 = t → Saddle.toE2 (d.flatten (g (e x))) ∈ N := by
  let c := inner Real (M.v : E3) (g p)
  let Q : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    fun t => R.trans (ezP d (c + t))
  have hQ : Qd Real ∞ (fun z : Real × E2 => Q z.1 z.2) :=
    (zAR d).comp
      (f := fun z : Real × E2 => (c + z.1, R z.2))
      ((contDiff_const.add contDiff_fst).prodMk (R.contDiff.comp contDiff_snd))
  have hQi : Qd Real ∞ (fun z : Real × E2 => (Q z.1).symm z.2) := by
    change ContDiff Real ∞ (fun z : Real × E2 =>
      R.symm ((ezP d (c + z.1)).symm z.2))
    exact R.symm.contDiff.comp ((zAS d).comp
      (f := fun z : Real × E2 => (c + z.1, z.2))
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  have amm (t : Real) (x : E2) (hx : x ∈ agC a)
      (hxt : -x 0 ^ 2 + x 1 ^ 2 = t) :
      Q t x = Saddle.toE2 (d.flatten (g (e x))) := by
    change ezP d (c + t) (R x) = _
    rw [zAQ]
    have hh : Saddle.toE3 (R x) (c + t) = d.frame (g (e x)) := by
      have hp := hR x hx
      have hz := d.bjF (g (e x))
      rw [zF x (hsource hx)] at hz
      ext i
      fin_cases i
      · exact congrArg (fun y : E2 => y 0) hp
      · exact congrArg (fun y : E2 => y 1) hp
      · change c + t = d.frame (g (e x)) 2
        dsimp [c]
        linarith
    rw [hh, d.frame.symm_apply_apply]
    rfl
  have sO (x : E2) (hx : x ∈ agC a) (t : Real) (ht : t ∈ Icc (-ε) ε) :
      (Q t x ∈ d.A (c + t) ↔ -x 0 ^ 2 + x 1 ^ 2 = t) ∧
      (Q t x ∈ d.B (c + t) ↔ -x 0 ^ 2 + x 1 ^ 2 = t) :=
    ⟨(zBN d (c + t) (R x)).trans (z8 x hx t ht).1,
      (zBO d (c + t) (R x)).trans (z8 x hx t ht).2⟩
  have hra : d.r < a := by linarith [d.r_pos]
  have cKl : agC d.r ⊆ agC a :=
    fun x hx => ⟨hx.1.trans hra.le, hx.2.trans hra.le⟩
  let V := Q 0 '' aiU (2 * d.r)
  have hV : IsOpen V := (Q 0).toHomeomorph.isOpenMap _ (drY _)
  have aFj (x : E2) (hx : x ∈ agC d.r)
      (hz : (d.flatten (g (e x))) 2 = inner Real (M.v : E3) (g p)) :
      Saddle.toE2 (d.flatten (g (e x))) ∈ V := by
    have hxt : -x 0 ^ 2 + x 1 ^ 2 = 0 := by
      change d.frame (d.D (g (e x))) 2 = _ at hz
      rw [d.bjF, d.brz, zF x (d.dGM hx)] at hz
      linarith
    refine ⟨x, ?_, amm 0 x (cKl hx) hxt⟩
    exact ⟨hx.1.trans_lt (by linarith [d.r_pos]), hx.2.trans_lt (by linarith [d.r_pos])⟩
  obtain ⟨εN, hεN, zBP, N, hN, hNc, hNV, agh, aX7, auI⟩ :=
    zzt hg d hsize zF V hV aFj
  have mre : closure N ⊆ Q 0 '' aiU (4 * d.r) := by
    apply hNV.trans
    apply image_mono
    intro x hx
    exact ⟨hx.1.trans (by linarith [d.r_pos]), hx.2.trans (by linarith [d.r_pos])⟩
  obtain ⟨εQ, hεQ, lU⟩ := qqn Q hQi.continuous
    hNc (drY _) mre
  let δ := min ε (min εN (min εQ (d.eta / 2)))
  have hδ : 0 < δ := lt_min hε (lt_min hεN (lt_min hεQ (half_pos d.aIP)))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδN : δ ≤ εN := (min_le_right _ _).trans (min_le_left _ _)
  have hδQ : δ ≤ εQ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδη : δ < d.eta :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self d.aIP)
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-εN) εN :=
    ⟨by linarith [ht.1], ht.2.trans hδN⟩
  refine ⟨δ, hδ, hδN.trans zBP, hδη, N, hN, hNc, Q, hQ, hQi, amm,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    exact sO x hx t ⟨by linarith [ht.1], ht.2.trans hδε⟩
  · intro t ht
    exact lU t ((abs_le.mpr ht).trans hδQ)
  · intro t ht
    exact agh t (htime ht)
  · intro t ht
    exact aX7 t (htime ht)
  · intro t ht
    exact auI t (htime ht)
theorem zAu
    (M : ama f) (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : Ql E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ds : Fin 3 → alJ M P p e,
      (ds 0).model = Saddle.shear ∧
      (ds 1).model = Saddle.Nested.shear (3 / 10) ∧
      (ds 2).model = Saddle.Nested.shear (3 / 10) ∧
      (ds 0).ap8 0 = Saddle.bGI ∧
      (ds 2).ap8 = bYh (ds 1).ap8 ∧
      1 < Saddle.Nested.height ((ds 1).ap8 0) ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height ((ds 1).ap8 0) = 0 ∧
      (∀ i, (ds i).D = (ds 0).D ∧ (ds i).frame = (ds 0).frame ∧
        (ds i).r = (ds 0).r ∧ (ds i).delta = (ds 0).delta ∧
        (ds i).strips = (ds 0).strips ∧ (ds i).a = (ds 0).a ∧
        (ds i).b = (ds 0).b ∧ (ds i).blB = (ds 0).blB ∧
        (ds i).blC = (ds 0).blC ∧ (ds i).ends = (ds 0).ends ∧
        (ds i).eta = (ds 0).eta ∧ (ds i).scale = (ds 0).scale) ∧
      (Nat.card (ds 0).ends.aE1 = 1 ∨
        Nat.card (ds 0).ends.aE1 = 2) ∧
      (∀ i, Nonempty (eYr (ds i))) ∧
      ∀ i,
        (∀ y, inner Real (M.v : E3) y = inner Real (M.v : E3) (g p) →
          (ds i).D y = y) ∧
        2 * (ds i).r < Real.sqrt (ds i).scale * (ds i).aPi ∧
        ∃ a δ : Real, 0 < a ∧ 0 < δ ∧ 8 * (ds i).r < a ∧
          δ ≤ (ds i).delta ∧ δ < (ds i).eta ∧ agC a ⊆ e.source ∧
          ∃ N : Set E2, IsOpen N ∧ Qj (closure N) ∧
            ∃ Q : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
              Qd Real ∞ (fun z : Real × E2 => Q z.1 z.2) ∧
              Qd Real ∞ (fun z : Real × E2 => (Q z.1).symm z.2) ∧
              (∀ t, ∀ x ∈ agC a, -x 0 ^ 2 + x 1 ^ 2 = t →
                Q t x = Saddle.toE2 ((ds i).flatten (g (e x)))) ∧
              (∀ x ∈ agC a, ∀ t ∈ Icc (-δ) δ,
                (Q t x ∈ (ds i).A (inner Real (M.v : E3) (g p) + t) ↔
                  -x 0 ^ 2 + x 1 ^ 2 = t) ∧
                (Q t x ∈ (ds i).B (inner Real (M.v : E3) (g p) + t) ↔
                  -x 0 ^ 2 + x 1 ^ 2 = t)) ∧
              (∀ t ∈ Icc (-δ) δ, closure N ⊆ Q t '' aiU (4 * (ds i).r)) ∧
              (∀ t ∈ Icc (-δ) δ,
                (ds i).A (inner Real (M.v : E3) (g p) + t) ∩ closure N =
                  (ds i).B (inner Real (M.v : E3) (g p) + t) ∩ closure N) ∧
              (∀ t ∈ Icc (-δ) δ,
                (ds i).A (inner Real (M.v : E3) (g p) + t) \ closure N =
                  (ds i).A (inner Real (M.v : E3) (g p)) \ closure N) ∧
              ∀ t ∈ Icc (-δ) δ, ∀ x ∈ agC (ds i).r,
                -x 0 ^ 2 + x 1 ^ 2 = t →
                  Saddle.toE2 ((ds i).flatten (g (e x))) ∈ N := by
  obtain ⟨ds, hm₀, hm₁, hm₂, hc₀, bmt, zBQ, zBR,
      aLO, hcount, bpj, z8⟩ :=
    zBS M hg P hP adJ hp hc e he0 hep he hei zF
  refine ⟨ds, hm₀, hm₁, hm₂, hc₀, bmt, zBQ, zBR, aLO, hcount, bpj, ?_⟩
  intro i
  obtain ⟨nT, hsize, a, ε, ha, hε, aby, hsource, R, hR, sO⟩ := z8 i
  obtain ⟨δ, hδ, hδd, hδη, N, hN, hNc, Q, hQ, hQi, amm,
      oW, lU, agh, aX7, auI⟩ :=
    zBM hg (ds i) hsize zF
      hε aby hsource R hR sO
  exact ⟨nT, hsize, a, δ, ha, hδ, aby, hδd, hδη, hsource,
    N, hN, hNc, Q, hQ, hQi, amm, oW, lU, agh, aX7, auI⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
