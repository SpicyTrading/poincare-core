/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part269
import PoincareCore.Part268
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem ab5n
    {a b : ℝ} (hab : (a : C0) = (b : C0)) :
    c53 a = c53 b := by
  apply ContinuousMap.ext
  intro x
  apply (Q0).injective
  simp only [i0V, hab]
theorem ab5o (theta : ℝ) (x : X0) :
    (Q0 (c53 theta x)).1.1 = (theta : C0) := by
  rw [i0V]
private theorem fybₚ
    {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f₀ f₁ f₂ g : E → X0}
    (h₀ : e5 d f₀ K.space) (h₁ : e5 d f₁ K.space)
    (h₂ : Qb f₂ K.space) (hg : Qb g K.space)
    (ao3 : ∀ y ∈ K.space, g y = f₀ y ∨ g y = f₁ y ∨ g y = f₂ y)
    (x : K.space) (hx : g x ≠ f₂ x) :
    ∃ (i : β) (J : SimplicialComplex ℝ E) (W : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧
      Subtype.val '' W ⊆ J.space ∧ MapsTo g J.space (d i).source ∧
      fF ((d i) ∘ g) J.space := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let U : Set K.space := {z | g z ≠ f₂ z}
  have hU : IsOpen U := (isClosed_eq hg.domRestrict h₂.domRestrict).isOpen_compl
  obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNU⟩ :=
    K.a7f hK x hU hx
  have hlocal : e5 d g N.space :=
    (h₀.restrict_finite N hN hNK).ejv hd.domain.cover hd.domain.compatible
      N hN (h₁.restrict_finite N hN hNK) (hg.mono hNK) (by
        intro y hy
        rcases ao3 y (hNK hy) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact ((hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)) h).elim)
  have hxN : (x : E) ∈ N.space := hVN ⟨x, hxV, rfl⟩
  obtain ⟨i, J, W, hJ, hJN, hW, hxW, hWJ, htarget, oA⟩ := hlocal.coordinates ⟨x, hxN⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxN⟩ : N.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨i, J, V ∩ (Subtype.val : K.space → E) ⁻¹' O,
    hJ, hJN.trans hNK, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzN : (z : E) ∈ N.space := hVN ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzN⟩ : N.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWJ ⟨⟨z, hzN⟩, hzW, rfl⟩
theorem aex.ab5p
    {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (a b : ℝ) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {Y g : E → X0} (hY : e5 d Y K.space) (hg : Qb g K.space)
    (ao3 : ∀ x ∈ K.space, g x = Y x ∨
      g x = c53 a (Y x) ∨ g x = c53 b (Y x)) :
    e5 d g K.space := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have ha := hd.rr5 a hY
  have hb := hd.rr5 b hY
  by_cases hab : (a : C0) = (b : C0)
  · apply hY.ejv hd.domain.cover hd.domain.compatible K hK ha hg
    intro x hx
    rcases ao3 x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [ab5n hab]; exact h)
  · refine ⟨hg, ?_⟩
    intro x
    by_cases hx : g x = c53 b (Y x)
    · have hx' : g x ≠ c53 a (Y x) := by
        intro he
        have hh := congrArg (fun z : X0 => (Q0 z).1.1) (he.symm.trans hx)
        exact hab (by simpa only [ab5o] using hh)
      exact fybₚ hd K hK hY hb ha.continuousOn hg
        (fun y hy => by
          rcases ao3 y hy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)) x hx'
    · exact fybₚ hd K hK hY ha hb.continuousOn hg ao3 x hx
theorem aa8.ab5q {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (a b : ℝ) (g : C(X0, X0))
    (ao3 : ∀ x, g x = q5 phi x ∨
      g x = c53 a (q5 phi x) ∨
      g x = c53 b (q5 phi x)) :
    aa8 e d (bNH g) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : Qb q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have hY := jw.cWY K hK akv
  have hg : e5 d (fun z => g (q z)) K.space :=
    hd.ab5p a b K hK hY
      (g.continuous.comp_continuousOn akv.continuousOn) (fun _ _ => ao3 _)
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem abWQ
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (x : R) :
    ∃ (K : SimplicialComplex ℝ V3) (q : V3 → R) (z : K.space),
      K.faces.Finite ∧ Qb q K.space ∧
      Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
      range (fun u : K.space => q u) ∈ 𝓝 x ∧
      e5 d (fun u => (q u : X)) K.space := by
  classical
  obtain ⟨i, _, K, V, _, hK, hV, hxV, _, hVi, hVK, hKt, hKR, _, _⟩ :=
    (kpg hd).coordinates x (mem_univ x)
  have iZw (u : V3) (hu : u ∈ K.space) : (d i).symm u ∈ R := by
    obtain ⟨y, _, hy⟩ := hKR hu
    exact hy ▸ y.property
  let q : V3 → R := fun u => if hu : u ∈ K.space then ⟨(d i).symm u, iZw u hu⟩ else x
  have abR (u : V3) (hu : u ∈ K.space) : (q u : X) = (d i).symm u := by simp [q, hu]
  have hq : Qb q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((d i).symm.continuousOn.mono hKt).congr abR)
  have hi : Topology.IsEmbedding (fun u : K.space => (q u : X)) := by
    have heq : (fun u : K.space => (q u : X)) = fun u : K.space => (d i).symm u :=
      funext (fun u => abR u u.property)
    rw [heq]
    exact (d i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun u : K.space => q u) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have hxK : d i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨d i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((abR _ hxK).trans ((d i).left_inv (hVi hxV)))
  have cpi : V ⊆ range (fun u : K.space => q u) := by
    intro y hy
    have hyK := hVK ⟨y, hy, rfl⟩
    exact ⟨⟨d i y, hyK⟩, Subtype.ext ((abR _ hyK).trans ((d i).left_inv (hVi hy)))⟩
  have akv : e5 d (fun u => (q u : X)) K.space := by
    apply (cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK)
      i hKt).congr
    intro u hu
    exact (abR u hu).symm
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv⟩
theorem abWR
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (x : R) (c : ℝ)
    (hx : aZi (ContinuousMap.id H)
      (aoO (Fin 1) (Fin 2) L x) ≠ (c : C)) :
    ∃ (K : SimplicialComplex ℝ V3) (q : V3 → R) (z : K.space),
      K.faces.Finite ∧ Qb q K.space ∧
      Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
      range (fun u : K.space => q u) ∈ 𝓝 x ∧
      e5 d (fun u => (q u : X)) K.space ∧
      ∀ u ∈ K.space, aZi (ContinuousMap.id H)
        (aoO (Fin 1) (Fin 2) L (q u)) ≠ (c : C) := by
  obtain ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv⟩ :=
    abWQ hd x
  let phase : C(R, C) := (aZi (ContinuousMap.id H)).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  let O : Set K.space := (fun y : K.space => phase (q y)) ⁻¹' {(c : C)}ᶜ
  have hO : IsOpen O := isOpen_compl_singleton.preimage (phase.continuous.comp hq.domRestrict)
  have hzO : z ∈ O := by change phase (q z) ≠ (c : C); rw [hqz]; exact hx
  obtain ⟨N, V, hN, hNK, hV, hzV, hVN, hNO⟩ :=
    K.a7f hK z hO hzO
  have hzN : (z : V3) ∈ N.space := hVN ⟨z, hzV, rfl⟩
  have iJ : range (fun u : N.space => q u) ∈ 𝓝 x := by
    obtain ⟨U, hU, hUV⟩ := hiq.isInducing.image_eq_isOpen_inter_range hV
    have hxU : x ∈ U := by
      rw [← hqz]
      exact (hUV.subset ⟨z, hzV, rfl⟩).1
    apply Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hxU) hrange)
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hUV.symm.subset hy
    exact ⟨⟨u, hVN ⟨u, hu, rfl⟩⟩, rfl⟩
  refine ⟨N, q, ⟨z, hzN⟩, hN, hq.mono hNK,
    hiq.comp (Topology.IsEmbedding.inclusion hNK), hqz, iJ,
    akv.restrict_finite N hN hNK, ?_⟩
  intro u hu
  exact hNO (show (⟨u, hNK hu⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hu)
theorem abWS
    {V β : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (a b : ℝ) (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (q : V → R) (akv : e5 d (fun u => (q u : X)) K.space)
    (ajN : ∀ u ∈ K.space, aZi (ContinuousMap.id H)
      (aoO (Fin 1) (Fin 2) L (q u)) ≠ (a : C)) :
    ∃ J : Set (SimplicialComplex ℝ V), J.Finite ∧
      (∀ N ∈ J, N.faces.Finite ∧ N.space ⊆ K.space ∧
        (MapsTo (fun u => (q u : X)) N.space (wQ (ContinuousMap.id H) a b) ∨
          MapsTo (fun u => (q u : X)) N.space (wQ (ContinuousMap.id H) b (a + p)))) ∧
      K.space ⊆ ⋃ N ∈ J, N.space := by
  let phase : C(R, C) := (aZi (ContinuousMap.id H)).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  let A := AddCircle.openPartialHomeomorphCoe p a
  let t : V → ℝ := fun u => A.symm (phase (q u))
  have hq : Qb q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have ef9 : fF t K.space :=
    ko1 hd (ContinuousMap.id H)
      (kpg hd) K hK q hq akv a ajN
  have ht (u : V) (hu : u ∈ K.space) : t u ∈ Ioo a (a + p) ∧ (t u : C) = phase (q u) :=
    ⟨A.map_target (ajN u hu), A.right_inv (ajN u hu)⟩
  obtain ⟨J, hJ, aiE, hcover⟩ := abWT ef9 (le_refl b)
  refine ⟨J, hJ, ?_, hcover⟩
  intro N hNJ
  obtain ⟨hN, hNK, hcase⟩ := aiE N hNJ
  refine ⟨hN, hNK, ?_⟩
  have nW (nW : MapsTo t N.space (Iic b)) :
      MapsTo (fun u => (q u : X)) N.space (wQ (ContinuousMap.id H) a b) := by
    intro u hu
    apply (bw1 (ContinuousMap.id H) a b (q u)).mpr
    exact ⟨t u, ⟨(ht u (hNK hu)).1.1.le, nW hu⟩, (ht u (hNK hu)).2⟩
  rcases hcase with h | h | h
  · exact Or.inl (nW h)
  · exact Or.inl (nW (fun u hu => (h hu).2))
  · right
    intro u hu
    apply (bw1 (ContinuousMap.id H) b (a + p) (q u)).mpr
    exact ⟨t u, ⟨h hu, (ht u (hNK hu)).1.2.le⟩, (ht u (hNK hu)).2⟩
end PoincareMT.aY.acr
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem aa8.rqO {ι κ : Type*}
    {e : ι → Qa X0 V3} {d : κ → Qa X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {a7o a7p acaN : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (theta : ℝ) (lX : theta = a ∨ theta = b)
    (selected : arQ e acaN (rG phi ⁻¹' {(theta : C0)}))
    (i : Fin selected.count) (sph : oG e (selected.components i)) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      j3 e (rG psi ⁻¹' AddCircle.nV p a b) ∧
      frontier (rG psi ⁻¹' AddCircle.nV p a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)} ∧
      ∃ (bRl : arQ e a7o (rG psi ⁻¹' {(a : C0)}))
        (bRm : arQ e a7p (rG psi ⁻¹' {(b : C0)})),
        bRl.complexity + bRm.complexity ≤ lower.complexity + upper.complexity ∧
        bRl.count + bRm.count < lower.count + upper.count := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨g, hg, ⟨H⟩, ⟨Fg⟩, nbK, nbL, abC, _, _, s, rho, jD, bJL⟩ :=
    acaO e d hd phi jw F a b ha hab hb he cW
  have oW : rG g ⁻¹' {(theta : C0)} =
      rG phi ⁻¹' {(theta : C0)} := by
    rcases lX with lX | lX
    · simpa only [lX] using nbK
    · simpa only [lX] using nbL
  have heG : j3 e (rG g ⁻¹' AddCircle.nV p a b) :=
    abC.symm ▸ he
  have hfG : frontier (rG g ⁻¹' AddCircle.nV p a b) =
      rG g ⁻¹' {(a : C0), (b : C0)} := by
    rw [abC, cW]
    have hsplit (q : X0 → C0) : q ⁻¹' {(a : C0), (b : C0)} =
        (q ⁻¹' {(a : C0)}) ∪ (q ⁻¹' {(b : C0)}) := by ext x; simp
    rw [hsplit, hsplit, nbK, nbL]
  obtain ⟨L, HB, c, K, hL, hK, hKs, hc, hi, hbase, hopen, zW, _⟩ :=
    bJL theta lX
  let r := min rho (min (b - a) (p - (b - a))) / 2
  have hr : 0 < r := by
    dsimp only [r]
    exact half_pos (lt_min jD (lt_min (sub_pos.mpr hab) (by linarith)))
  have bhb : r < min rho (min (b - a) (p - (b - a))) := by
    dsimp only [r] at hr ⊢
    linarith
  have a2A : r < rho := bhb.trans_le (min_le_left _ _)
  have eHC : r < b - a := bhb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have f4L : r < p - (b - a) := bhb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨acaP, cHm, rt4⟩ := L.bJ0 hL (show -r < r by linarith)
  have hsub : L.space ×ˢ Icc (-r) r ⊆ K.space := by
    rw [hKs]
    exact prod_mono subset_rfl (Icc_subset_Icc (neg_le_neg a2A.le) a2A.le)
  have bAO : e5 e c (L.space ×ˢ Icc (-r) r) :=
    rt4 ▸ hc.restrict_finite acaP cHm (rt4.subset.trans hsub)
  have e1C : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-r) r : Set ((s → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hsub)
  obtain ⟨J, HJ, hJ, hJL, _, ffw, hcJ, hiJ, acaQ⟩ :=
    ab9C L hL HB selected.components
      (fun j => (selected.component j).1.isClosed) selected.disjoint selected.cover c hr
      bAO e1C hbase (hopen r hr a2A.le) i
  have nbM : selected.components i ⊆ rG g ⁻¹' {(theta : C0)} :=
    (selected.component i).2.2.1.trans oW.symm.subset
  let sign : ℝ := if theta = a then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by
    dsimp only [sign]
    split_ifs <;> simp
  have acaR (z : (s → ℝ × V3) × ℝ) (hz : z ∈ J.space ×ˢ Icc (-r) r) :
      rG g (c z) = ((theta + sign * z.2 : ℝ) : C0) := by
    have hzL := SimplicialComplex.zV hJL hz.1
    have hzt : z.2 ∈ Icc (-rho) rho :=
      (Icc_subset_Icc (neg_le_neg a2A.le) a2A.le) hz.2
    simpa only [AddCircle.coe_add] using zW z.1 hzL z.2 hzt
  obtain ⟨psi, aad, ⟨Hnew⟩, hid, ejt, eju, bRl, bRm, gbf, hcount⟩ :=
    hg.acaT hI hd Fg ha hab hb heG hfG
      (lower.kqu nbK.symm) (upper.kqu nbL.symm)
      theta lX sph nbM J hJ HJ c hr eHC f4L hcJ hiJ ffw acaQ
      sign hsign acaR
  refine ⟨psi, aad, ⟨H.trans Hnew⟩, hid, ejt, eju, bRl, bRm, ?_, ?_⟩
  · simpa only [arQ.acaJ] using gbf
  · simpa only [arQ.acaK] using hcount
end PoincareMT.aY
end
