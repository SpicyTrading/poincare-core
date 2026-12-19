/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part454
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
namespace bFA
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T : Bool → ℝ} {S : ℝ} {U : Set d6}
  (C : bFA gamma sigma T S U)
theorem lfF (e : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.radius e)) :
    C.chart e (s, 0) ∈ C.carrier e :=
  ((C.b5F e).symm.subset (Or.inl ⟨s, hs, (C.c0e e s).symm⟩)).1
theorem jxO (e : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.radius e)) :
    C.chart e (0, s) ∈ C.carrier e :=
  ((C.b5F e).symm.subset (Or.inr ⟨s, hs, (C.c0f e s).symm⟩)).1
theorem disjoint_of_ne (e f : Bool) (hef : e ≠ f) : Disjoint (C.carrier e) (C.carrier f) := by
  cases e <;> cases f
  · exact (hef rfl).elim
  · exact C.separated
  · exact C.separated.symm
  · exact (hef rfl).elim
end bFA
private theorem lcJ (B : bWH) :
    B.rE.akz ⊆ B.rE.carrier :=
  fun _ hp => B.rE.aoL.frontier_subset
    (B.rE.b9t (Or.inl (Or.inl (Or.inl hp))))
private theorem fLe (p : Prop) [Decidable p] (A : Set d6) :
    (if p then A else ∅) ⊆ A := by
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _
private theorem fLf (B : bWH) (right : Bool)
    {p : d6}
    (hp : p ∈ if right then B.rE.ajW else B.rE.akV)
    (jG : p ∈ B.rE.akz) : p = (B.rE.ajE right).map 0 := by
  rw [← B.rE.aVu] at hp
  obtain ⟨t, ht, heq⟩ := hp
  have ht0 := (eNB B.rE right ht).mp
    (heq.symm ▸ jG)
  simpa only [ht0] using heq.symm
namespace bWM
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (D : bWM C b)
theorem dQg (e : Bool) (i : D.bPf) :
    C.carrier e ∩ (D.awF i).rE.carrier ⊆
      (D.awF i).rE.akV ∪ (D.awF i).rE.ajW := by
  intro p hp
  rcases i with ⟨f, i⟩ | (f | i)
  · by_cases hef : e = f
    · subst f
      have h := (D.joined.dAG e i).subset hp
      cases e
      · exact Or.inl (fLe _ _ h)
      · exact Or.inr (fLe _ _ h)
    · have he : e = !f := by
        cases e <;> cases f
        · exact (hef rfl).elim
        · rfl
        · rfl
        · exact (hef rfl).elim
      subst e
      exact (disjoint_left.mp (D.joined.ldK f i) hp.1 hp.2).elim
  · exact (disjoint_left.mp (D.joined.ldM e f) hp.1 hp.2).elim
  · have hc : p ∈ C.carrier false ∪ C.carrier true := by
      cases e
      · exact Or.inl hp.1
      · exact Or.inr hp.1
    have h := (D.dAG i).subset ⟨hc, hp.2⟩
    rcases h with h | h
    · exact Or.inl (fLe _ _ h)
    · exact Or.inr (fLe _ _ h)
theorem eNC (e : Bool) (i : D.bPf) :
    C.carrier e ∩ (D.awF i).rE.akz ⊆
      {C.chart e (C.radius e, 0), C.chart e (0, C.radius e)} := by
  intro p hp
  have csP := lcJ (D.awF i) hp.2
  have bO9 (f : Bool) (h : p = C.chart f (0, C.radius f)) :
      p = C.chart e (0, C.radius e) := by
    by_cases hef : e = f
    · subst f
      exact h
    · exact (disjoint_left.mp (C.disjoint_of_ne e f hef) hp.1
        (h.symm ▸ C.jxO f (C.radius f) ⟨(C.radius_pos f).le, le_rfl⟩)).elim
  rcases i with ⟨f, i⟩ | (f | i)
  · by_cases hef : e = f
    · subst f
      have h := (D.joined.dAG e i).subset ⟨hp.1, csP⟩
      cases e
      · change p ∈ (if (D.joined.chain false).cut i.castSucc = C.radius false
          then ((D.joined.chain false).rE i).akV else ∅) at h
        by_cases j8 : (D.joined.chain false).cut i.castSucc = C.radius false
        · rw [if_pos j8] at h
          have hb := fLf (.bx6 (D.joined.chain false) i) false h hp.2
          change p = (((D.joined.chain false).rE i).ajE false).map 0 at hb
          rw [(D.joined.chain false).eJh] at hb
          change p = gamma false ((D.joined.chain false).cut i.castSucc) at hb
          rw [j8] at hb
          exact Or.inl (hb.trans (C.c0e false (C.radius false)).symm)
        · rw [if_neg j8] at h
          exact h.elim
      · change p ∈ (if (D.joined.chain true).cut i.succ = T true - C.radius true
          then ((D.joined.chain true).rE i).ajW else ∅) at h
        by_cases j8 : (D.joined.chain true).cut i.succ = T true - C.radius true
        · rw [if_pos j8] at h
          have hb := fLf (.bx6 (D.joined.chain true) i) true h hp.2
          change p = (((D.joined.chain true).rE i).ajE true).map 0 at hb
          rw [(D.joined.chain true).eJh] at hb
          change p = gamma true ((D.joined.chain true).cut i.succ) at hb
          rw [j8] at hb
          exact Or.inl (hb.trans (C.c0e true (C.radius true)).symm)
        · rw [if_neg j8] at h
          exact h.elim
    · have he : e = !f := by
        cases e <;> cases f
        · exact (hef rfl).elim
        · rfl
        · rfl
        · exact (hef rfl).elim
      subst e
      exact (disjoint_left.mp (D.joined.ldK f i) hp.1 csP).elim
  · exact (disjoint_left.mp (D.joined.ldM e f) hp.1 csP).elim
  · have hc : p ∈ C.carrier false ∪ C.carrier true := by
      cases e
      · exact Or.inl hp.1
      · exact Or.inr hp.1
    have h := (D.dAG i).subset ⟨hc, csP⟩
    rcases h with h | h
    · by_cases j8 : D.third.cut i.castSucc = C.radius (if D.reversed then true else false)
      · rw [if_pos j8] at h
        have hb := fLf (.bx6 D.third i) false h hp.2
        change p = ((D.third.rE i).ajE false).map 0 at hb
        rw [D.third.eJh] at hb
        change p = sigma (if D.reversed then S - D.third.cut i.castSucc
          else D.third.cut i.castSucc) at hb
        rw [j8] at hb
        apply Or.inr
        apply bO9 (if D.reversed then true else false)
        apply hb.trans
        rw [C.c0f]
        cases D.reversed <;> rfl
      · rw [if_neg j8] at h
        exact h.elim
    · by_cases j8 : D.third.cut i.succ = S - C.radius (if D.reversed then false else true)
      · rw [if_pos j8] at h
        have hb := fLf (.bx6 D.third i) true h hp.2
        change p = ((D.third.rE i).ajE true).map 0 at hb
        rw [D.third.eJh] at hb
        change p = sigma (if D.reversed then S - D.third.cut i.succ
          else D.third.cut i.succ) at hb
        rw [j8] at hb
        apply Or.inr
        apply bO9 (if D.reversed then false else true)
        apply hb.trans
        rw [C.c0f]
        cases D.reversed <;> simp only [Bool.false_eq_true, if_false, if_true, sub_sub_cancel]
      · rw [if_neg j8] at h
        exact h.elim
theorem lfG (i : D.bPf) :
    (D.awF i).rE.carrier \ (D.awF i).rE.akz ⊆ U := by
  rcases i with ⟨e, i⟩ | (e | i)
  · exact (D.joined.chain e).cQP i
  · exact D.joined.patch.cQP e
  · exact D.third.cQP i
theorem lfH (hU : IsOpen U) (A : gv0 C)
    (e : Bool) (j : Bool × Bool)
    (hj : if C.positive e then j = (true, true) else j ≠ (true, true)) (i : D.bPf) :
    (A.face e j).carrier ∩ (D.awF i).rE.carrier ⊆
      ((A.face e j).boundary 0).map '' Icc (0 : ℝ) 1 := by
  apply lcE (C.chart e) (C.radius_pos e)
    (A.face e) (C.positive e) ?_ (A.ab0 e) (A.second e) (A.first e) (A.chord e)
    (fun j => ⟨A.coordinates e j, A.basis e j, A.smooth e j, A.yF e j,
      A.source e j, A.carrier e j, A.boundary e j⟩)
    (D.awF i).rE (disjoint_frontier_iff_isOpen.mpr hU).symm (D.lfG i)
    (C.fLM e) ?_ ?_ j hj
  · simpa only [awP, if_true, Prod.fst_zero, Prod.snd_zero,
      zero_add, one_mul, add_zero] using
      C.d7g e (true, true) (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩
  · rintro p ⟨(⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩), hp⟩
    · exact D.eNC e i
        ⟨C.jxO e _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
          mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩, hp⟩
    · exact D.eNC e i
        ⟨C.lfF e _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
          mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩, hp⟩
  · rw [A.fLS]
    exact D.dQg e i
end bWM
end PoincareMT
end
end
