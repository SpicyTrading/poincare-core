/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part325
import PoincareCore.Part324
import PoincareCore.Part327
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem eeO (data : ayn M P p e) (y : E3) :
    data.toalJ.flatten y 2 = inner Real (M.v : E3) y :=
  (data.bjF (data.D y)).trans (data.brz y)
private theorem qw9 (data : ayn M P p e) (y : E3) :
    y ∈ data.toalJ.aKX ↔
      y ∈ data.toalJ.flatten '' range g ∧
        y 2 ∈ data.toalJ.I := by
  have jU : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  simp only [alJ.aKX, mem_iUnion]
  constructor
  · rintro ⟨z, hz, hy, hyz⟩
    subst z
    exact ⟨jU ▸ hy, hz⟩
  · rintro ⟨hy, hz⟩
    exact ⟨y 2, hz, jU ▸ hy, rfl⟩
private theorem zN8 (data : ayn M P p e) (i : Fin 3) :
    aQL data.ends (data.labels i) ∩
      {q | inner Real (M.v : E3) (g q) ∈ data.toalJ.I} =
        range (a01 data i) := by
  generalize agN : data.labels i = j
  rcases j with j | j
  · have lW : a01 data i = data.ends.bhT j := by
      simp only [a01, agN]
    rw [lW]
    ext q
    constructor
    · rintro ⟨hq, hh⟩
      rcases hq with hq | ⟨x, hx, rfl⟩
      · obtain ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩ := hq
        have heq := (data.ends.lower j.1.1 j.1.2 j.2).by4 z t ht
        have civ : t = data.ends.adT := by
          change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM at hh
          rw [heq] at hh
          exact le_antisymm ht.2 hh.1
        exact ⟨z, by simp only [axt.bhT, civ]⟩
      · have hout := data.ends.j6c j.1.1 j.1.2 x hx
        change inner Real (M.v : E3) (g (j.1.1.chart x)) ∈ data.toalJ.I at hh
        rw [j.1.1.bGJ x hx] at hh
        exact False.elim (hout.elim (fun h => (not_lt_of_ge hh.1) h)
          (fun h => (not_lt_of_ge hh.2) h))
    · rintro ⟨z, rfl⟩
      refine ⟨Or.inl (data.ends.j57 j z), ?_⟩
      change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM
      rw [data.ends.gN1]
      exact ⟨le_rfl, data.ends.bwz.le⟩
  · have lW : a01 data i = data.ends.bt5 j := by
      simp only [a01, agN]
    rw [lW]
    ext q
    constructor
    · rintro ⟨hq, hh⟩
      rcases hq with hq | ⟨x, hx, rfl⟩
      · change q ∈ (data.ends.upper j.1.1 j.1.2 j.2).region at hq
        rw [(data.ends.upper j.1.1 j.1.2 j.2).cnr] at hq
        obtain ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩ := hq
        have heq := (data.ends.upper j.1.1 j.1.2 j.2).by4 z t ht
        have civ : t = data.ends.adM := by
          change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM at hh
          rw [heq] at hh
          exact le_antisymm hh.2 ht.1
        exact ⟨z, by simp only [axt.bt5, civ]⟩
      · have hout := data.ends.j6c j.1.1 j.1.2 x hx
        change inner Real (M.v : E3) (g (j.1.1.chart x)) ∈ data.toalJ.I at hh
        rw [j.1.1.bGJ x hx] at hh
        exact False.elim (hout.elim (fun h => (not_lt_of_ge hh.1) h)
          (fun h => (not_lt_of_ge hh.2) h))
    · rintro ⟨z, rfl⟩
      refine ⟨Or.inl (data.ends.j58 j z), ?_⟩
      change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM
      rw [data.ends.mvc]
      exact ⟨data.ends.bwz.le, le_rfl⟩
theorem zN9 (data : ayn M P p e) (i : Fin 3) :
    range (fun q : S1 => data.toalJ.flatten
      (g (a01 data i q))) =
        data.toalJ.C i ∩ data.toalJ.aKX := by
  change range ((data.toalJ.flatten ∘ g) ∘ a01 data i) = _
  rw [range_comp, ← zN8 data i]
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hh⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hq, (qw9 data _).mpr ⟨?_, ?_⟩⟩
    · exact mem_image_of_mem _ (mem_range_self q)
    · simpa only [Function.comp_def, mem_ofPred_eq, eeO] using hh
  · rintro ⟨⟨q, hq, rfl⟩, hh⟩
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    simpa only [Function.comp_def, mem_ofPred_eq, eeO] using
      ((qw9 data _).mp hh).2
variable (data : ayn M P p e)
  (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
  (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
  (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
  (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
  (apm : ∀ z ∈ data.toalJ.I,
    Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
  (ae0 : ∀ i, ayP Φ 1 ''
    (data.toalJ.C i ∩ data.toalJ.aKX) =
      data.toalJ.awq i ∩ data.toalJ.aqh)
include hH hχ apm ae0
theorem iI6 (i : Fin 3) :
    range (fun q : S1 => H (data.toalJ.flatten
      (g (a01 data i q)))) =
        range (fun q : S1 => data.toalJ.flatten
          (data.toalJ.aa7 (data.am9 i q))) := by
  have h := iI3 data Φ χ H hH hχ apm ae0 i
  rw [data.cUq i, ← eY1 data Φ χ H hH hχ apm,
    ← image_inter (f := (H : E3 → E3)) H.injective,
    ← zN9 data i] at h
  rw [← range_comp] at h
  change (range fun q : S1 => H (data.toalJ.flatten
    (g (a01 data i q)))) = _ at h
  refine h.trans ?_
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, q.property, rfl⟩
theorem zOa (i : Fin 3) :
    range (fun q : S1 => data.toalJ.flatten.symm
      (H (data.toalJ.flatten (g (a01 data i q))))) =
        range (fun q : S1 => data.toalJ.aa7 (data.am9 i q)) := by
  have h := congrArg (fun s : Set E3 => data.toalJ.flatten.symm '' s)
    (iI6 data Φ χ H hH hχ apm ae0 i)
  simpa only [← range_comp, Function.comp_def, Diffeomorph.symm_apply_apply] using h
theorem qxa (i : Fin 3) (x : E2)
    (hx : x ∈ sphere (0 : E2) 1) :
    inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
      match data.labels i with
      | .inl _ => data.ends.adT
      | .inr _ => data.ends.adM := by
  have hm : data.toalJ.flatten
      (data.toalJ.aa7 (data.am9 i x)) ∈
        range (fun q : S1 => H (data.toalJ.flatten
          (g (a01 data i q)))) := by
    rw [iI6 data Φ χ H hH hχ apm ae0 i]
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨q, hq⟩ := hm
  have hh := congrArg (fun y : E3 => y 2) hq
  dsimp only at hh
  rw [hH] at hh
  change data.toalJ.flatten (g (a01 data i q)) 2 =
    data.toalJ.flatten
      (data.toalJ.aa7 (data.am9 i x)) 2 at hh
  rw [eeO, eeO] at hh
  rw [← hh]
  generalize agN : data.labels i = j
  rcases j with j | j
  · simpa only [a01, agN] using data.ends.gN1 j q
  · simpa only [a01, agN] using data.ends.mvc j q
theorem j70 (i : Fin 3) (j : data.ends.aE1)
    (agN : data.labels i = Sum.inl j) :
    inner Real (M.v : E3) (data.toalJ.aa7 (data.aZa i)) <
      data.ends.adT ∧
    ∀ x ∈ sphere (0 : E2) 1,
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adT := by
  have lW (x : E2) (hx : x ∈ sphere (0 : E2) 1) :
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adT := by
    simpa only [agN] using
      qxa data Φ χ H hH hχ apm ae0 i x hx
  rcases f3U data i with hl | hu
  · exact ⟨hl.1, lW⟩
  · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2) (x := 0)).mpr
      (show (0 : Real) ≤ 1 by norm_num)
    have hne := data.ends.bwz.ne
    exact False.elim (hne ((lW x hx).symm.trans (hu.2 x hx)))
theorem j71 (i : Fin 3) (j : data.ends.aLu)
    (agN : data.labels i = Sum.inr j) :
    data.ends.adM <
      inner Real (M.v : E3) (data.toalJ.aa7 (data.aZa i)) ∧
    ∀ x ∈ sphere (0 : E2) 1,
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adM := by
  have lW (x : E2) (hx : x ∈ sphere (0 : E2) 1) :
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adM := by
    simpa only [agN] using
      qxa data Φ χ H hH hχ apm ae0 i x hx
  rcases f3U data i with hl | hu
  · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2) (x := 0)).mpr
      (show (0 : Real) ≤ 1 by norm_num)
    have hne := data.ends.bwz.ne
    exact False.elim (hne ((hl.2 x hx).symm.trans (lW x hx)))
  · exact ⟨hu.1, lW⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.af4
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zNk
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y) (y : E3) :
    ((Rz.trans H).trans Rz) y =
      ayP (dWC Φ) (χ (-y 2)) y := by
  change Rz (H (Rz y)) = _
  rw [hH, j7J]
  have h := j7Q Φ (χ (-y 2)) (Rz y)
  simpa only [cvY] using h.symm
theorem zNl
    (H F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (C D : Fin 3 → Set E3) (W : Set E3)
    (hfix : EqOn F id (Rz '' W))
    (hcap : ∀ i, F '' (((Rz.trans H).trans Rz) '' (Rz '' C i)) = Rz '' D i) :
    ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      EqOn G id W ∧ ∀ i, G '' (H '' C i) = D i := by
  refine ⟨(Rz.trans F).trans Rz, ?_, ?_⟩
  · intro y hy
    change Rz (F (Rz y)) = y
    rw [hfix (mem_image_of_mem Rz hy)]
    exact cvY y
  · intro i
    have hinner : ((Rz.trans H).trans Rz) '' (Rz '' C i) = Rz '' (H '' C i) := by
      simp only [image_image, Diffeomorph.coe_trans, comp_apply, cvY]
    have h := congrArg (fun S : Set E3 => Rz '' S) (hcap i)
    rw [hinner] at h
    simpa only [image_image, Diffeomorph.coe_trans, comp_apply, cvY,
      image_id'] using h
theorem zNm
    {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (R : ama M.bjG) (hv : R.v = M.v)
    (oC : ∀ q, R.D (M.bjG q) =
      Poincare.Geometry.Euclidean.arS
        (mem_sphere_zero_iff_norm.mp M.v.property) (M.D (f q))) :
    ∃ Q : amr (R.v : E3) (fun q => R.D (M.bjG q))
      (Poincare.Geometry.Euclidean.arS
        (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g), Q.core = P.core := by
  rw [hv, funext oC]
  exact ⟨P.reflected (mem_sphere_zero_iff_norm.mp M.v.property),
    P.qrM (mem_sphere_zero_iff_norm.mp M.v.property)⟩
end Poincare.Manifold.kG.ahp.a8d.af4
end
end
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.Planar
open adw
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
private def mrO
    {g' : S2 → E3} {B' : Set Real}
    {D : adw v g B} {D' : adw v g' B'}
    (hc : D'.chart = D.chart) (hz : D'.center = D.center) (hs : D'.scale = D.scale)
    (hh : ∀ q, inner Real v (g' q) = inner Real v (g q))
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    aUX D' C h a b where
  delta := A.delta
  avI := A.avI
  chart := A.chart
  source := A.source
  smooth := A.smooth
  bru := A.bru
  height := A.height
  boundary := by simpa only [hz, hc] using A.boundary
  retained := by simpa only [hz] using A.retained
  interior := by simpa only [hz] using A.interior
  by4 := by
    intro q t ht
    rw [hh]
    exact A.by4 q t (hz ▸ ht)
  component := by simpa only [hc] using A.component
  b7p := hs ▸ A.b7p
private def iHS {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : blD D C h a b) :
    aUX D.a0a C (fun q => -h q) (-b) (-a) :=
  mrO (D := D.reflected) (D' := D.a0a)
    rfl rfl rfl (fun _ => rfl) A.reflected
private def iHT {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    blD D.a0a C (fun q => -h q) (-b) (-a) where
  reflected := {
    delta := A.delta
    avI := A.avI
    chart := A.chart
    source := by simpa only [neg_neg] using A.source
    smooth := A.smooth
    bru := A.bru
    height := by simpa only [neg_neg] using A.height
    boundary := by simpa only [reflected, a0a, neg_neg] using A.boundary
    retained := by simpa only [reflected, a0a, neg_neg] using A.retained
    interior := by simpa only [reflected, a0a, neg_neg] using A.interior
    by4 := by
      intro q t ht
      simpa only [comp_apply, aWU, neg_neg] using
        A.by4 q t (by simpa only [reflected, a0a, neg_neg] using ht)
    component := by simpa only [reflected, a0a, neg_neg] using A.component
    b7p := by simpa only [reflected, a0a, neg_neg] using A.b7p }
private theorem mrP {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : blD D C h a b) :
    (iHS A).region = A.region := rfl
private theorem mrQ {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    (iHT A).region = A.region := by
  change A.chart '' (univ ×ˢ Icc (- -D.center) (- -b)) = A.region
  simp only [neg_neg, aUX.region]
namespace muX
theorem zM2 (A : axt v g B C) (hv : ‖v‖ = 1) :
    ∃ R : axt v (arS hv ∘ g) (Neg.neg '' B) C,
      R.caps = A.caps.map (fun D => D.a0a) ∧
      R.height = (fun q => -A.height q) ∧
      R.lowerBound = -A.upperBound ∧ R.adT = -A.adM ∧
      R.adM = -A.adT ∧ R.upperBound = -A.lowerBound ∧
      ∃ e : A.a67 ≃ R.a67,
        ∀ i, aQL R (e i) = aQL A i := by
  classical
  let LR : List (adw v (arS hv ∘ g) (Neg.neg '' B)) :=
    A.caps.map (fun D => D.a0a)
  have jG (D) (hD : D ∈ LR) (hz : D.center < -A.adM) :
      ∃ L : aUX D C (fun q => -A.height q) (-A.upperBound) (-A.adM),
        ∃ E, ∃ hE : E ∈ A.caps, ∃ hEz : A.adM < E.center,
          E.a0a = D ∧ L.region = (A.upper E hE hEz).region := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    have hEz : A.adM < E.center := neg_lt_neg_iff.mp hz
    exact ⟨iHS (A.upper E hE hEz), E, hE, hEz, rfl,
      mrP _⟩
  choose lower jG using jG
  have j4 (D) (hD : D ∈ LR) (hz : -A.adT < D.center) :
      ∃ L : blD D C (fun q => -A.height q) (-A.adT) (-A.lowerBound),
        ∃ E, ∃ hE : E ∈ A.caps, ∃ hEz : E.center < A.adT,
          E.a0a = D ∧ L.region = (A.lower E hE hEz).region := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    have hEz : E.center < A.adT := neg_lt_neg_iff.mp hz
    exact ⟨iHT (A.lower E hE hEz), E, hE, hEz, rfl,
      mrQ _⟩
  choose upper j4 using j4
  have gy8 (D) (hD : D ∈ A.caps) (hz : A.adM < D.center) :
      (lower D.a0a (List.mem_map.mpr ⟨D, hD, rfl⟩)
        (neg_lt_neg hz)).region = (A.upper D hD hz).region := by
    obtain ⟨E, hE, hEz, heq, hreg⟩ := jG D.a0a
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (neg_lt_neg hz)
    have he : E = D := fq7 hv heq
    subst E
    exact hreg
  have fq8 (D) (hD : D ∈ A.caps) (hz : D.center < A.adT) :
      (upper D.a0a (List.mem_map.mpr ⟨D, hD, rfl⟩)
        (neg_lt_neg hz)).region = (A.lower D hD hz).region := by
    obtain ⟨E, hE, hEz, heq, hreg⟩ := j4 D.a0a
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (neg_lt_neg hz)
    have he : E = D := fq7 hv heq
    subst E
    exact hreg
  let R : axt v (arS hv ∘ g) (Neg.neg '' B) C := {
    caps := LR
    eYt := by
      rw [List.pairwise_map]
      exact A.eYt
    ezJ := by
      rw [A.ezJ]
      congr 1
      ext q
      simp only [mem_iUnion, LR, List.mem_map]
      constructor
      · rintro ⟨D, hD, hq⟩
        exact ⟨D.a0a, ⟨D, hD, rfl⟩, hq⟩
      · rintro ⟨_, ⟨D, hD, rfl⟩, hq⟩
        exact ⟨D, hD, hq⟩
    height := fun q => -A.height q
    dsc := A.dsc.neg
    cUo := by
      intro q hq
      filter_upwards [A.cUo q hq] with x hx
      simp only [comp_apply, aWU, hx]
    lowerBound := -A.upperBound
    adT := -A.adM
    adM := -A.adT
    upperBound := -A.lowerBound
    eYA := neg_lt_neg A.eYB
    bwz := neg_lt_neg A.bwz
    eYB := neg_lt_neg A.eYA
    fq9 := fun q hq =>
      ⟨neg_lt_neg (A.fq9 q hq).2, neg_lt_neg (A.fq9 q hq).1⟩
    lower := lower
    upper := upper
    gN6 := by
      intro D hD hz E hE hw hne
      obtain ⟨D₀, hD₀, hz₀, rfl, hrD⟩ := jG D hD hz
      obtain ⟨E₀, hE₀, hw₀, rfl, hrE⟩ := jG E hE hw
      rw [hrD, hrE]
      exact A.gN7 D₀ hD₀ hz₀ E₀ hE₀ hw₀ (fun heq => hne (congrArg _ heq))
    gN7 := by
      intro D hD hz E hE hw hne
      obtain ⟨D₀, hD₀, hz₀, rfl, hrD⟩ := j4 D hD hz
      obtain ⟨E₀, hE₀, hw₀, rfl, hrE⟩ := j4 E hE hw
      rw [hrD, hrE]
      exact A.gN6 D₀ hD₀ hz₀ E₀ hE₀ hw₀ (fun heq => hne (congrArg _ heq))
    ezX := by
      ext q
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic, neg_le_neg_iff]
      constructor
      · rintro ⟨D, hD, hz, hq⟩
        obtain ⟨E, hE, hEz, rfl, hr⟩ := jG D hD hz
        exact A.ezY.subset (mem_iUnion_of_mem E (mem_iUnion_of_mem hE
          (mem_iUnion_of_mem hEz (hr ▸ hq))))
      · intro hq
        obtain ⟨D, hD, hz, hq⟩ := by
          simpa only [mem_iUnion] using A.ezY.superset hq
        exact ⟨D.a0a, List.mem_map.mpr ⟨D, hD, rfl⟩,
          neg_lt_neg hz, (gy8 D hD hz).symm ▸ hq⟩
    ezY := by
      ext q
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici, neg_le_neg_iff]
      constructor
      · rintro ⟨D, hD, hz, hq⟩
        obtain ⟨E, hE, hEz, rfl, hr⟩ := j4 D hD hz
        exact A.ezX.subset (mem_iUnion_of_mem E (mem_iUnion_of_mem hE
          (mem_iUnion_of_mem hEz (hr ▸ hq))))
      · intro hq
        obtain ⟨D, hD, hz, hq⟩ := by
          simpa only [mem_iUnion] using A.ezX.superset hq
        exact ⟨D.a0a, List.mem_map.mpr ⟨D, hD, rfl⟩,
          neg_lt_neg hz, (fq8 D hD hz).symm ▸ hq⟩
    ezN := by
      intro D hD
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      rcases A.ezN E hE with hl | hu
      · exact Or.inr (neg_lt_neg hl)
      · exact Or.inl (neg_lt_neg hu)
    iHU := by
      intro D hD q hq hh
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      rw [qrR] at hh
      filter_upwards [A.iHU E hE q hq hh] with x hx
      simp only [comp_apply, aWU, hx] }
  let eL : A.aLu ≃ R.aE1 := Equiv.ofBijective
    (fun i => ⟨⟨i.1.1.a0a, List.mem_map.mpr ⟨i.1.1, i.1.2, rfl⟩⟩,
      neg_lt_neg i.2⟩) (by
      constructor
      · intro i j hij
        apply Subtype.ext
        apply Subtype.ext
        exact fq7 hv (congrArg (fun i => i.1.1) hij)
      · rintro ⟨⟨D, hD⟩, hz⟩
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
        refine ⟨⟨⟨E, hE⟩, neg_lt_neg_iff.mp hz⟩, ?_⟩
        rfl)
  let eU : A.aE1 ≃ R.aLu := Equiv.ofBijective
    (fun i => ⟨⟨i.1.1.a0a, List.mem_map.mpr ⟨i.1.1, i.1.2, rfl⟩⟩,
      neg_lt_neg i.2⟩) (by
      constructor
      · intro i j hij
        apply Subtype.ext
        apply Subtype.ext
        exact fq7 hv (congrArg (fun i => i.1.1) hij)
      · rintro ⟨⟨D, hD⟩, hz⟩
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
        refine ⟨⟨⟨E, hE⟩, neg_lt_neg_iff.mp hz⟩, ?_⟩
        rfl)
  let e : A.a67 ≃ R.a67 :=
    (Equiv.sumCongr eU eL).trans (Equiv.sumComm _ _)
  refine ⟨R, rfl, rfl, rfl, rfl, rfl, rfl, e, ?_⟩
  rintro (i | i)
  · change (upper i.1.1.a0a _ _).region ∪
        i.1.1.a0a.chart '' closedBall 0 1 =
      (A.lower i.1.1 i.1.2 i.2).region ∪ i.1.1.chart '' closedBall 0 1
    rw [fq8]
    rfl
  · change (lower i.1.1.a0a _ _).region ∪
        i.1.1.a0a.chart '' closedBall 0 1 =
      (A.upper i.1.1 i.1.2 i.2).region ∪ i.1.1.chart '' closedBall 0 1
    rw [gy8]
    rfl
theorem qwg
    {v' : E3} {g' : S2 → E3} {B' : Set Real} {C' : Set S2}
    (A : axt v' g' B' C') (hv' : ‖v'‖ = 1)
    (hv : v' = v) (hg : arS hv' ∘ g' = g)
    (hB : Neg.neg '' B' = B) (hC : C' = C) :
    ∃ R : axt v g B C,
      R.adT = -A.adM ∧ R.adM = -A.adT ∧
      ∃ e : A.a67 ≃ R.a67,
        ∀ i, aQL R (e i) = aQL A i := by
  subst v
  subst g
  subst B
  subst C
  obtain ⟨R, _, _, _, hl, hu, _, e, he⟩ := zM2 A hv'
  exact ⟨R, hl, hu, e, he⟩
end muX
open akl.Terminal.Reflection
theorem qwh {v : E3} (hv : ‖v‖ = 1) (g : S2 → E3) :
    (fun q => inner Real v (arS hv (g q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real v (arS hv (g y))) q = 0} =
    Neg.neg '' ((fun q => inner Real v (g q)) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (g y)) q = 0}) := by
  have hc :
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real v (arS hv (g y))) q = 0} =
      {q | mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (g y)) q = 0} :=
    Set.ext (mrN hv g)
  rw [hc, image_image]
  exact image_congr (fun q _ => aWU hv _)
theorem zM3
    {f : S2 → E3} {p : S2} (s : cvT f p)
    (s' : cvT s.reduction.bjG p)
    (hv : s'.reduction.v = s.reduction.v)
    (aSm : s'.leaf =
      arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) ∘ s.leaf)
    (lP : s'.path.core = s.path.core)
    (oC : ∀ q, s'.reduction.D (s.reduction.bjG q) =
      arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property)
        (s.reduction.D (f q)))
    (d : ahp.alJ s'.reduction s'.path p s'.chart) :
    ∃ A : axt (s.reduction.v : E3) s.leaf
      ((fun q => inner Real (s.reduction.v : E3) (s.reduction.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0})
      s.path.core,
      A.adT = -d.ends.adM ∧ A.adM = -d.ends.adT ∧
      ∃ e : d.ends.a67 ≃ A.a67,
        ∀ i, aQL A (e i) = ahp.aQL d.ends i := by
  let hv' : ‖(s'.reduction.v : E3)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp s'.reduction.v.property
  have hg : arS hv' ∘ s'.leaf = s.leaf := by
    rw [aSm]
    funext q
    simp only [comp_apply]
    have hvv : (s'.reduction.v : E3) = (s.reduction.v : E3) := congrArg Subtype.val hv
    simp only [hvv, cF9]
  have ae5 :
      (fun q => inner Real (s'.reduction.v : E3)
        (s'.reduction.D (s.reduction.bjG q))) =
      (fun q => inner Real (s.reduction.v : E3)
        (arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property)
          (s.reduction.D (f q)))) := by
    funext q
    rw [oC q, hv]
  have hB :
      Neg.neg '' ((fun q => inner Real (s'.reduction.v : E3)
        (s'.reduction.D (s.reduction.bjG q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s'.reduction.v : E3)
            (s'.reduction.D (s.reduction.bjG y))) q = 0}) =
      (fun q => inner Real (s.reduction.v : E3) (s.reduction.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0} := by
    rw [ae5, qwh]
    simp only [image_image, neg_neg]
  obtain ⟨A, hl, hu, e, he⟩ := muX.qwg d.ends hv'
    (congrArg Subtype.val hv) hg hB lP
  exact ⟨A, hl, hu, e, fun i => he i⟩
end Poincare.Manifold.kG.ahp.a8d.Planar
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
def iIY {f : S2 → E3} {p : S2}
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
    (L : d.ends.a67 ≃ A.a67) :
    alJ s.reduction s.path p s.chart := by
  let J := arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property)
  have hh (q : S2) : inner Real (s'.reduction.v : E3) (s'.leaf q) =
      -inner Real (s.reduction.v : E3) (s.leaf q) := by
    rw [hv, hg]
    exact aWU _ _
  have hnorm (x : E2) : ‖a5V x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hball (x : E2) (hx : x ∈ closedBall 0 d.aPi) :
      a5V x ∈ closedBall 0 d.aPi := by
    simpa only [mem_closedBall, dist_zero_right, hnorm] using hx
  refine {
    D := (J.trans d.D).trans J
    frame := (J.trans d.frame).trans Rz
    bjF := ?_
    ezG := qwA.comp (d.ezG.comp (qwB _))
    ezH := ?_
    r := d.r
    delta := d.delta
    r_pos := d.r_pos
    dGM := ?_
    avI := d.avI
    eYz := d.eYz
    brz := ?_
    strips := d.strips
    a := d.a
    b := d.b
    blB := fun i t => d.blB i (-t)
    blC := fun i t => d.blC i (-t)
    eeL := ?_
    model := d.model.trans Rz
    aqJ := ?_
    transport := (Rz.trans d.transport).trans J
    scale := d.scale
    iO := d.iO
    ap8 := bGL d.ap8
    c3Q := (iHR _ d.c3Q).1
    c3P := (iHQ _ d.c3P d.dsb).1
    dsb := (iHQ _ d.c3P d.dsb).2
    aPi := d.aPi
    cKT := d.cKT
    eeR := fun x hx => ⟨mem_univ _, d.eeR (hball x hx)⟩
    dsa := ?_
    bUz := ?_
    matching := ?_
    ends := A
    eta := d.eta
    aIP := d.aIP
    dWi := d.dWi
    bYi := ?_
    bYj := ?_
    labels := d.labels.trans L
    aZa := d.aZa
    dGP := ?_ }
  · intro y
    change -(d.frame (J y) 2) = _
    rw [d.bjF, hv]
    simp [J]
  · change Rz (d.frame (J 0)) = 0
    rw [show J 0 = 0 from qwC _, d.ezH]
    ext i
    fin_cases i <;> simp
  · apply qws
    rw [← he]
    exact d.dGM
  · intro y
    change inner Real (s.reduction.v : E3) (J (d.D (J y))) = _
    rw [aWU, ← hv, d.brz, hv, aWU, neg_neg]
  · apply qwz
    simpa only [hv, hg, he, comp_assoc, comp_apply] using d.eeL
  · rcases d.aqJ with h | h
    · exact Or.inr (Or.inr (Or.inl (congrArg (fun F => F.trans Rz) h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (fun F => F.trans Rz) h)))
  · intro x hx
    have hs := d.dsa _ (hball x hx)
    have hs' := (show Real.sqrt d.scale • a5V x ∈
      (bGL s.chart).source from by simpa only [he] using hs).2
    change a5V (Real.sqrt d.scale • a5V x) ∈ s.chart.source at hs'
    simpa only [map_smul, eYZ] using hs'
  · intro y
    change inner Real (s.reduction.v : E3) (J (d.transport (Rz y))) =
      inner Real (s.reduction.v : E3) (s.leaf p) + d.scale *
        (y 2 - Rz (d.model (bGL d.ap8 0)) 2)
    have hT := d.bUz (Rz y)
    rw [hh] at hT
    have hT' : inner Real (s.reduction.v : E3) (d.transport (Rz y)) =
        -inner Real (s.reduction.v : E3) (s.leaf p) +
          d.scale * (Rz y 2 - d.model (d.ap8 0) 2) := by
      simpa only [hv] using hT
    rw [aWU, hT']
    rw [(iHR _ d.c3Q).2]
    simp only [j7J]
    ring
  · intro x hx
    change J (d.transport (Rz (Rz (d.model (d.ap8 (a5V x)))))) = _
    rw [cvY, d.matching _ (hball x hx)]
    simp only [hg, he, comp_apply]
    change J (J (s.leaf (s.chart (a5V
      (Real.sqrt d.scale • a5V x))))) = _
    simp only [J, cF9, map_smul, eYZ]
  · rw [hl, d.bYj, hh]
    ring
  · rw [hu, d.bYi, hh]
    ring
  · intro i hmem
    apply d.dGP i
    change inner Real (s.reduction.v : E3) (J (d.transport (Rz (Rz (d.model (d.aZa i)))))) ∈
      Icc A.adT A.adM at hmem
    rw [cvY, aWU, hl, hu] at hmem
    simpa only [hv, mem_Icc] using
      And.intro (neg_le_neg_iff.mp hmem.2) (neg_le_neg_iff.mp hmem.1)
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem mq5
    (k : S1 → E3) (hk : ContMDiff (𝓡 1) (𝓡 3) ∞ k)
    (hki : Injective k) (hkd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 3) k q))
    (z : Real) (hz : ∀ q, k q 2 = z) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Saddle.toE2 ∘ k) := by
  have hp : ContMDiff (𝓡 3) (𝓡 2) ∞ Saddle.toE2 := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  have hl : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x => Saddle.toE3 x z) := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
    · exact contDiff_const
  have heq : (fun x => Saddle.toE3 x z) ∘ (Saddle.toE2 ∘ k) = k := by
    funext q
    ext i
    fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hz, Function.comp_def]
  apply bj0 (hp.comp hk)
  · intro q r hqr
    apply hki
    rw [← heq]
    exact congrArg (fun x => Saddle.toE3 x z) hqr
  · intro q
    have hd := hkd q
    rw [← heq, mfderiv_comp q ((hl _).mdifferentiableAt (by simp))
      (((hp.comp hk) q).mdifferentiableAt (by simp))] at hd
    intro u v huv
    apply hd
    exact congrArg (mfderiv (𝓡 2) (𝓡 3) (fun x => Saddle.toE3 x z)
      ((Saddle.toE2 ∘ k) q)) huv
private theorem mq6
    (C : Fin 2 → S1 → E2) (hC : ∀ i, Continuous (C i))
    (hinj : Injective (fun x : Fin 2 × S1 => C x.1 x.2)) :
    ¬ IsPreconnected (⋃ i, range (C i)) := by
  intro hc
  have hdis : Disjoint (range (C 0)) (range (C 1)) := by
    apply disjoint_left.mpr
    rintro x ⟨q, hq⟩ ⟨r, hr⟩
    have hi := congrArg Prod.fst (hinj (a₁ := (0,q)) (a₂ := (1,r)) (hq.trans hr.symm))
    exact (by decide : (0 : Fin 2) ≠ 1) hi
  have hcover : (⋃ i, range (C i)) ⊆ range (C 0) ∪ range (C 1) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hs := isPreconnected_iff_subset_of_disjoint_closed.mp hc
    (range (C 0)) (range (C 1)) (isCompact_range (hC 0)).isClosed
    (isCompact_range (hC 1)).isClosed hcover (by rw [hdis.inter_eq, inter_empty])
  let q : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  rcases hs with hs | hs
  · exact disjoint_left.mp hdis (hs (mem_iUnion_of_mem 1 (mem_range_self q))) (mem_range_self q)
  · exact disjoint_left.mp hdis (mem_range_self q) (hs (mem_iUnion_of_mem 0 (mem_range_self q)))
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zBB
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) q = 0 → q = p)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (hcount : Nat.card d.ends.aE1 = 2) :
    ∃ r δ : Real, 0 < r ∧ agC r ⊆ e.source ∧
      0 < δ ∧ δ < d.eta ∧ δ < r ^ 2 ∧
      ∀ t ∈ Ioc (0 : Real) δ,
        ∃ C : Fin 2 → S1 → E2,
          (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
          Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
          (⋃ i, range (C i)) = d.A (inner Real (M.v : E3) (g p) - t) ∧
          ∀ i s, s ∈ Icc (-aFW r t) (aFW r t) →
            Saddle.toE2 (d.flatten (g (e (aUW t i s)))) ∈ range (C i) := by
  classical
  obtain ⟨r, δ, hr, _, hrs, hδ, hδη, hδr, mrI⟩ :=
    M.mrj hg P hP adJ hp hc e he0 hep he hei zF d.aIP
  refine ⟨r, δ, hr, hrs, hδ, hδη, hδr, ?_⟩
  intro t ht
  let z := inner Real (M.v : E3) (g p) - t
  have hz : z ∈ Ico d.ends.adT (inner Real (M.v : E3) (g p)) := by
    rw [d.bYi]
    dsimp [z]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨A, nW, _, _, hcase⟩ := mrI t ht.1 ht.2
  have agN : ∃ E : Fin 2 ≃ A.aE1,
      ∀ i, bM1 e r t i ⊆ range (A.bhT (E i)) := by
    rcases hcase with ⟨hone, _⟩ | ⟨_, E, hE⟩
    · exfalso
      obtain ⟨C, hC, hinj, hcover⟩ := zBZ hg d hunique hcount hz
      have hnot : ¬ IsPreconnected (d.A z) := by
        rw [← hcover]
        exact mq6 C (fun i => (hC i).contMDiff.continuous) hinj
      apply hnot
      apply (zzF hg d z).mpr
      obtain ⟨i, hi⟩ := Nat.card_eq_one_iff_exists.mp hone
      have oW : {q : S2 | inner Real (M.v : E3) (g q) = z} =
          range (A.bhT i) := by
        dsimp [z]
        rw [← nW, ← A.ezM]
        ext q
        simp only [mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩
          rwa [hi j] at hj
        · intro hq
          exact ⟨i, hq⟩
      rw [oW]
      exact isPreconnected_range (A.eeN i).1.continuous
    · exact ⟨E, hE⟩
  obtain ⟨E, hE⟩ := agN
  let s (i : Fin 2) := A.bhT (E i)
  have hs (i : Fin 2) := (A.eeN (E i)).1
  have hsd (i : Fin 2) := (A.eeN (E i)).2.2
  have hsi : Injective (fun x : Fin 2 × S1 => s x.1 x.2) := by
    rintro ⟨i, q⟩ ⟨j, v⟩ heq
    have hpq := A.gN2 (a₁ := (E i,q)) (a₂ := (E j,v)) heq
    exact Prod.ext (E.injective (congrArg Prod.fst hpq))
      (congrArg (fun x : A.aE1 × S1 => x.2) hpq)
  let k (i : Fin 2) : S1 → E3 := d.flatten ∘ g ∘ s i
  let C (i : Fin 2) : S1 → E2 := Saddle.toE2 ∘ k i
  have hge := M.tree.bhS hg
  have hk (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 3) ∞ (k i) :=
    d.flatten.contMDiff.comp (hge.contMDiff.comp (hs i))
  have hkd (i : Fin 2) (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 3) (k i) q) := by
    dsimp [k]
    rw [mfderiv_comp q ((d.flatten.contMDiff _).mdifferentiableAt (by simp))
      (((hge.contMDiff.comp (hs i)) q).mdifferentiableAt (by simp)),
      mfderiv_comp q ((hge.contMDiff _).mdifferentiableAt (by simp))
        (((hs i) q).mdifferentiableAt (by simp))]
    exact (d.flatten.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((ccE hge _).comp (hsd i q))
  have ezQ (i : Fin 2) (q : S1) : k i q 2 = z :=
    ((d.bjF (d.D (g (s i q)))).trans (d.brz _)).trans
      ((A.gN1 (E i) q).trans nW)
  have jU (i : Fin 2) (q : S1) : Saddle.toE3 (C i q) z = k i q := by
    ext j
    fin_cases j <;> simp [C, Saddle.toE2, Saddle.toE3, ezQ, Function.comp_def]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mq5 (k i) (hk i)
      (d.flatten.injective.comp (hge.isEmbedding.injective.comp
        (A.eeN (E i)).2.1)) (hkd i) z (ezQ i)
  · intro x y hxy
    apply hsi
    apply hge.isEmbedding.injective
    apply d.flatten.injective
    exact (jU x.1 x.2).symm.trans ((congrArg (fun x => Saddle.toE3 x z) hxy).trans
      (jU y.1 y.2))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, q, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hx
      change Saddle.toE3 (C i q) z ∈ d.flatten '' range g
      rw [jU]
      exact mem_image_of_mem _ (mem_range_self (s i q))
    · rintro ⟨_, ⟨q, rfl⟩, hqx⟩
      have hq : inner Real (M.v : E3) (g q) = A.adT := by
        rw [nW]
        have hcq := congrArg (fun y : E3 => y 2) hqx
        rw [show d.flatten (g q) 2 = inner Real (M.v : E3) (g q) from
          (d.bjF (d.D (g q))).trans (d.brz _)] at hcq
        exact hcq
      have hmem : q ∈ ⋃ i, range (A.bhT i) := A.ezM.symm ▸ hq
      obtain ⟨j, v, hv⟩ := by simpa only [mem_iUnion, mem_range] using hmem
      refine mem_iUnion.mpr ⟨E.symm j, v, ?_⟩
      change Saddle.toE2 (d.flatten (g (A.bhT (E (E.symm j)) v))) = x
      rw [E.apply_symm_apply, hv, hqx]
      ext i
      fin_cases i <;> rfl
  · intro i u hu
    obtain ⟨q, hq⟩ := hE i (mem_image_of_mem e (mem_image_of_mem _ hu))
    refine ⟨q, ?_⟩
    exact congrArg (fun q => Saddle.toE2 (d.flatten (g q))) hq
end Poincare.Manifold.kG.akl.Terminal
end
end
