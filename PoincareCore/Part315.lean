/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part303
import PoincareCore.Part302
import PoincareCore.Part306
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => Diffeomorph
local notation:max "Qc" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
open ahp
private theorem zNE
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (F : Qb (𝓡 3) (𝓡 3) E3 E3 ∞) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (F ∘ g) := by
  apply Poincare.Geometry.Manifold.bj0
    (F.contMDiff.comp hg.contMDiff) (F.injective.comp hg.isEmbedding.injective)
  intro q
  rw [mfderiv_comp q (F.contMDiff.mdifferentiable (by simp) _)
    (hg.contMDiff.mdifferentiable (by simp) q)]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (g q)).injective.comp
    (ccE hg q)
private theorem j6e
    (F : Qb (𝓡 3) (𝓡 3) E3 E3 ∞) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q : S2 => F q) := by
  have hc := contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)
  apply Poincare.Geometry.Manifold.bj0
    (F.contMDiff.comp hc) (F.injective.comp Subtype.val_injective)
  intro q
  rw [mfderiv_comp q (F.contMDiff.mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) q)]
  apply (F.mfderivToContinuousLinearEquiv (by simp) (q : E3)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere q
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
private theorem zNF
    (Φ : Real → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (S : Set E2) (z : Real) :
    H '' Saddle.slice S z = Saddle.slice (Φ (χ z) z '' S) z := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  have r8 (x : E2) (c : Real) : Saddle.toE2 (Saddle.toE3 x c) = x := by
    ext i
    fin_cases i <;> rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Saddle.toE2 x ∈ S ∧ x 2 = z at hx
    rw [hH]
    change Saddle.toE2 (Saddle.toE3 _ (x 2)) ∈ Φ (χ z) z '' S ∧ x 2 = z
    rw [r8, hx.2]
    exact ⟨mem_image_of_mem _ hx.1, rfl⟩
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    refine ⟨Saddle.toE3 x z, ⟨?_, rfl⟩, ?_⟩
    · simpa only [r8] using hx
    · rw [hH]
      change Saddle.toE3 (Φ (χ z) z (Saddle.toE2 (Saddle.toE3 x z))) z = y
      rw [r8, hxy, ← hy, jU]
theorem eY1
    (data : ayn M P p e)
    (Φ : Real → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z) :
    H '' data.toalJ.aKX = data.toalJ.aqh := by
  exact Saddle.qwd Φ χ _ _ H
    (zNF Φ χ H hH) hχ apm
theorem iI3
    (data : ayn M P p e)
    (Φ : Real → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) :
    (H '' data.toalJ.C i) ∩ data.toalJ.aqh =
      data.toalJ.awq i ∩ data.toalJ.aqh := by
  conv_lhs =>
    rw [← eY1 data Φ χ H hH hχ apm,
      ← image_inter (f := (H : E3 → E3)) H.injective]
  rw [← ae0 i]
  apply image_congr
  intro y hy
  obtain ⟨z, hyz⟩ := mem_iUnion.mp hy.2
  obtain ⟨hz, hyz⟩ := mem_iUnion.mp hyz
  rw [hH, hχ (y 2) (hyz.2 ▸ hz)]
private theorem qwV
    {s : S2 → E3} (hs : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ s)
    (m : Qa E2 S2) (hms : closedBall 0 1 ⊆ m.source)
    (hm : Qc (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qc (𝓡 2) (𝓡 2) ∞ m.symm m.target) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞
      (fun q : S1 => s (m q)) := by
  let mp : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { m with contMDiffOn_toFun := hm, contMDiffOn_invFun := hmi }
  have hsrc (q : S1) : (q : E2) ∈ m.source := hms (sphere_subset_closedBall q.property)
  have hmc : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun q : S1 => m q) :=
    hm.comp_contMDiff contMDiff_coe_sphere hsrc
  apply Poincare.Geometry.Manifold.bj0
    (hs.contMDiff.comp hmc)
    (fun q r h => Subtype.val_injective (m.injOn (hsrc q) (hsrc r)
      (hs.isEmbedding.injective h)))
  intro q
  rw [mfderiv_comp q (hs.contMDiff.mdifferentiable (by simp) _)
    (hmc.mdifferentiable (by simp) q)]
  apply (ccE hs (m q)).comp
  change Injective (mfderiv (𝓡 1) (𝓡 2)
    ((m : E2 → S2) ∘ (Subtype.val : S1 → E2)) q)
  rw [mfderiv_comp q
    (((hm q (hsrc q)).contMDiffAt (m.open_source.mem_nhds (hsrc q))).mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 1) (m := ∞) (E := E2)).mdifferentiable (by simp) q)]
  apply ((mp.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hsrc q)).mfderivToContinuousLinearEquiv
    (by simp)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere q
theorem zNG
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) :
    ∃ R : Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
      R '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      R '' ball (0 : E2) 1 = ball (0 : E2) 1 ∧
      ∀ x ∈ sphere (0 : E2) 1,
        data.toalJ.flatten
          (data.toalJ.aa7 (data.am9 i (R x))) =
            H (data.toalJ.flatten (g (data.aUY i x))) := by
  let a : S1 → E3 := fun q => H (data.toalJ.flatten (g (data.aUY i q)))
  let b : S1 → E3 := fun q => data.toalJ.flatten
    (data.toalJ.aa7 (data.am9 i q))
  have ha := qwV
    (zNE (M.tree.bhS hg)
      (data.toalJ.flatten.trans H))
    (data.aUY i) (data.dGS i) (data.dWk i)
    (data.ezU i)
  have hb := qwV
    (j6e (data.toalJ.aa7.trans
      data.toalJ.flatten))
    (data.am9 i) (data.cvS i) (data.dWl i)
    (data.eeU i)
  have hrange : range a = range b := by
    have h := iI3 data Φ χ H hH hχ apm ae0 i
    conv_lhs at h =>
      rw [← eY1 data Φ χ H hH hχ apm,
        ← image_inter (f := (H : E3 → E3)) H.injective, data.ezW]
    rw [data.cUq, image_image] at h
    simpa only [image_eq_range, comp_def] using h
  obtain ⟨q, hq⟩ := ha.nL8 hb hrange
  obtain ⟨R, hR, hRc, hRo⟩ := j5t q
  refine ⟨R, hRc, hRo, ?_⟩
  intro x hx
  rw [hR ⟨x, hx⟩]
  exact hq ⟨x, hx⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def aQL {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (ends : adw.axt v g B C)
    (i : ends.a67) : Set S2 :=
  ends.c3O i ∪ match i with
    | .inl d => d.1.1.chart '' closedBall 0 1
    | .inr d => d.1.1.chart '' closedBall 0 1
structure alJ
    {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qa E2 S2) where
  D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞
  frame : Qb (𝓡 3) (𝓡 3) E3 E3 ∞
  bjF : ∀ y, frame y 2 = inner Real (M.v : E3) y
  ezG : Isometry frame
  ezH : frame 0 = 0
  r : Real
  delta : Real
  r_pos : 0 < r
  dGM : agC r ⊆ e.source
  avI : 0 < delta
  eYz : delta < r ^ 2
  brz : ∀ y, inner Real (M.v : E3) (D y) = inner Real (M.v : E3) y
  strips : Fin 2 → Qa (Real × Real) S2
  a : Fin 2 → Real
  b : Fin 2 → Real
  blB : Fin 2 → Real → Real
  blC : Fin 2 → Real → Real
  eeL : ∀ t ∈ Icc (-delta) delta,
    (∀ i, ContinuousAt (blB i) t ∧ ContinuousAt (blC i) t ∧
      a i < blB i t ∧ blB i t < blC i t ∧
      blC i t < b i) ∧
    (D ∘ g) '' {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p) + t} =
      (D ∘ g ∘ e) '' (agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
      (⋃ i, (fun s => g (strips i (s, 0)) + t • (M.v : E3)) '' Icc (a i) (b i)) ∧
    (D ∘ g) '' ({q | inner Real (M.v : E3) (g q) =
      inner Real (M.v : E3) (g p) + t} \ e '' aiU r) =
      ⋃ i, (fun s => g (strips i (s, 0)) + t • (M.v : E3)) ''
        Icc (blB i t) (blC i t)
  model : Qb (𝓡 3) (𝓡 3) E3 E3 ∞
  aqJ : model = Saddle.shear ∨ model = Saddle.Nested.shear (3/10) ∨
    model = Saddle.shear.trans Rz ∨ model = (Saddle.Nested.shear (3/10)).trans Rz
  transport : Qb (𝓡 3) (𝓡 3) E3 E3 ∞
  scale : Real
  iO : 0 < scale
  ap8 : Qa E2 S2
  c3Q : 0 ∈ ap8.source
  c3P : Qc (𝓡 2) (𝓡 2) ∞ ap8 ap8.source
  dsb : Qc (𝓡 2) (𝓡 2) ∞ ap8.symm ap8.target
  aPi : Real
  cKT : 0 < aPi
  eeR : closedBall 0 aPi ⊆ ap8.source
  dsa : ∀ x ∈ closedBall 0 aPi,
    Real.sqrt scale • x ∈ e.source
  bUz : ∀ y, inner Real (M.v : E3) (transport y) =
    inner Real (M.v : E3) (g p) + scale * (y 2 - model (ap8 0) 2)
  matching : ∀ x ∈ closedBall 0 aPi,
    transport (model (ap8 x)) = g (e (Real.sqrt scale • x))
  ends : adw.axt (M.v : E3) g
    ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) P.core
  eta : Real
  aIP : 0 < eta
  dWi : eta < delta
  bYi : ends.adT = inner Real (M.v : E3) (g p) - eta
  bYj : ends.adM = inner Real (M.v : E3) (g p) + eta
  labels : Fin 3 ≃ ends.a67
  aZa : Fin 3 → S2
  dGP : ∀ i, inner Real (M.v : E3)
    (transport (model (aZa i))) ∉ Icc ends.adT ends.adM
namespace alJ
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
def flatten (d : alJ M P p e) := d.D.trans d.frame
def aa7 (d : alJ M P p e) := d.model.trans d.transport
def I (d : alJ M P p e) := Icc d.ends.adT d.ends.adM
def A (d : alJ M P p e) (z : Real) : Set E2 :=
  {x | Saddle.toE3 x z ∈ d.flatten '' range g}
def B (d : alJ M P p e) (z : Real) : Set E2 :=
  {x | Saddle.toE3 x z ∈ d.flatten '' (d.aa7 '' sphere (0 : E3) 1)}
def C (d : alJ M P p e) (i : Fin 3) : Set E3 :=
  (d.flatten ∘ g) '' aQL d.ends (d.labels i)
def a8e (d : alJ M P p e) (i : Fin 3) : Set S2 :=
  closure (connectedComponentIn
    {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} (d.aZa i))
def awq (d : alJ M P p e) (i : Fin 3) : Set E3 :=
  (fun q : S2 => d.flatten (d.aa7 q)) '' d.a8e i
def aKX (d : alJ M P p e) : Set E3 :=
  ⋃ z ∈ d.I, Saddle.slice (d.A z) z
def aqh (d : alJ M P p e) : Set E3 :=
  ⋃ z ∈ d.I, Saddle.slice (d.B z) z
end alJ
structure ayn
    {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qa E2 S2)
    extends alJ M P p e where
  aUY : Fin 3 → Qa E2 S2
  dGS : ∀ i, closedBall 0 1 ⊆ (aUY i).source
  dWk : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (aUY i) (aUY i).source
  ezU : ∀ i,
    Qc (𝓡 2) (𝓡 2) ∞ (aUY i).symm (aUY i).target
  ezV : ∀ i, aUY i '' closedBall 0 1 = aQL ends (labels i)
  am9 : Fin 3 → Qa E2 S2
  cvS : ∀ i, closedBall 0 1 ⊆ (am9 i).source
  dWl : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (am9 i) (am9 i).source
  eeU : ∀ i,
    Qc (𝓡 2) (𝓡 2) ∞ (am9 i).symm (am9 i).target
  cir : ∀ i, am9 i '' closedBall 0 1 = toalJ.a8e i
  dGT : toalJ.flatten '' range g =
    toalJ.aKX ∪ ⋃ i, toalJ.C i
  dGU : toalJ.flatten ''
    (toalJ.aa7 '' sphere (0 : E3) 1) =
      toalJ.aqh ∪ ⋃ i, toalJ.awq i
  ezW : ∀ i, toalJ.C i ∩ toalJ.aKX =
    (toalJ.flatten ∘ g ∘ aUY i) '' sphere (0 : E2) 1
  cUq : ∀ i,
    toalJ.awq i ∩ toalJ.aqh =
      (fun x => toalJ.flatten
        (toalJ.aa7 (am9 i x))) '' sphere (0 : E2) 1
  dWm : Pairwise (fun i j =>
    Disjoint (toalJ.C i) (toalJ.C j))
  de4 : Pairwise (fun i j =>
    Disjoint (toalJ.awq i) (toalJ.awq j))
def ayP
    (Φ : Real → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞) (t : Real) (y : E3) : E3 :=
  Saddle.toE3 (Φ t (y 2) (Saddle.toE2 y)) (y 2)
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold.ahV
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qpZ
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ q : S2, h q ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    (acR : IsConnected (h ⁻¹' {a})) : IsConnected (h ⁻¹' {b}) := by
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, _, mqz, _, hδ,
    hΦ, _, _, ao2⟩ :=
    f2X hh hab l7
  let := ahu hh U hreg 1 a
  let := ahu hh U hreg 1 b
  obtain ⟨et, het⟩ := ao2 b ⟨hab, le_rfl⟩
  have himage : (fun x => Φ (b - a, x)) '' (h ⁻¹' {a}) = h ⁻¹' {b} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let xa : akZ h U a :=
        ⟨⟨x, (inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) hx⟩, hx⟩
      have an1 : Φ (b - a, x) = aai h U b (et xa) := (het xa).symm
      change h (Φ (b - a, x)) = b
      rw [an1]
      exact (et xa).property
    · intro hy
      let yb : akZ h U b :=
        ⟨⟨y, (inter_eq_right.mp (kL b ⟨hab, le_rfl⟩)) hy⟩, hy⟩
      let xa := et.symm yb
      refine ⟨aai h U a xa, xa.property, ?_⟩
      change Φ (b - a, aai h U a xa) = y
      rw [← het xa, show xa = et.symm yb from rfl, et.apply_symm_apply]
      rfl
  rw [← himage]
  apply acR.image
  apply hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
  intro x hx
  refine ⟨⟨by linarith, by linarith⟩, mqz ?_⟩
  exact ⟨(inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) hx, hx⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
