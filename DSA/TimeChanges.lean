/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeVirtual

@[expose] public section

/-!
# Width of one rank in one unit

Use the mark and both endpoints of each nonempty child as test slots.
Every real or virtual request of this rank that meets the unit contains
one of the tests. This gives one estimate for both sorts of requests.
-/
namespace DSA.Time
open Finset
variable {ι : Type} (X : Instance ι) (α a : ℚ) (U : Node ι) (s : ℚ)

noncomputable def branches : Finset (Node ι) := by
  classical
  exact (children X α a U).filter fun V => ∃ k, V = branch X α a U s k

noncomputable def tests : Finset ℚ := by
  classical
  exact insert s ((branches X α a U s).biUnion fun V =>
    if h : V.times.Nonempty then {V.times.min' h,V.times.max' h} else ∅)

variable {X α a U s} {R V : Node ι} {d p : ℕ} {q : Ranked ι} {t : ℚ}

theorem mem_branches : V ∈ branches X α a U s ↔
    V ∈ children X α a U ∧ ∃ k, V = branch X α a U s k := by
  classical
  exact mem_filter

theorem branches_card (hp : 0 < α) (hf : 2*α ≤ 1) (ha : 0 < a) :
    (branches X α a U s).card ≤ ⌊2/a⌋₊+1 := by
  classical
  let B := longs X U.jobs U.times (marks X α U) s
  let I := U.times.image (part X B a)
  have he : branches X α a U s ⊆ I.image (branch X α a U s) := by
    intro V hv
    obtain ⟨hc,k,rfl⟩ := mem_branches.mp hv
    obtain ⟨t,ht⟩ := (mem_children.mp hc).1
    obtain ⟨hu,_,_,hp⟩ := (mem_slots X).mp ht
    exact mem_image.mpr ⟨k,mem_image.mpr ⟨t,hu,hp⟩,rfl⟩
  exact ((card_le_card he).trans card_image_le).trans
    (part_count X B ha (((marked X α U).longs_le hp s).trans hf) _)

theorem tests_card (hp : 0 < α) (hf : 2*α ≤ 1) (ha : 0 < a) :
    (tests X α a U s).card ≤ 2*(⌊2/a⌋₊+1)+1 := by
  classical
  unfold tests
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _V ∈ branches X α a U s, 2)
  · apply sum_le_sum
    intro V _
    split
    · exact (card_insert_le _ _).trans (by simp)
    · simp
  · rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (branches_card hp hf ha)

theorem Ranked.Valid.test (h : Ranked.Valid X α a R p q)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ha : 0 < a)
    (hu : InUnit (marks X α q.node) s t) (ht : q.Active X t) :
    ∃ r ∈ tests X α a q.node s, q.Active X r := by
  classical
  by_cases he : s = t
  · subst t
    exact ⟨s,mem_insert_self _ _,ht⟩
  let k := part X (longs X q.node.jobs q.node.times (marks X α q.node) s) a t
  let V := branch X α a q.node s k
  have ht' : t ∈ V.times :=
    (mem_slots X).mpr ⟨(h.original ht).1,hu,lt_of_le_of_ne hu.2.1 he,rfl⟩
  have hn : V.times.Nonempty := ⟨t,ht'⟩
  have hc : V ∈ children X α a q.node := mem_children.mpr ⟨hn,s,k,rfl⟩
  have hb : V ∈ branches X α a q.node s := mem_branches.mpr ⟨hc,k,rfl⟩
  have both (r : ℚ) (hr : r = V.times.min' hn ∨ r = V.times.max' hn) :
      r ∈ tests X α a q.node s := by
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨V,hb,?_⟩)
    simpa [hn] using hr
  rcases h.endpoint root ha (level_next.mpr ⟨q.node,h.2.1.node,hc⟩)
      (Nat.lt_succ_self _) hn ht' ht with hl | hr
  · exact ⟨_,both _ (Or.inl rfl),hl⟩
  · exact ⟨_,both _ (Or.inr rfl),hr⟩

theorem ranked_load (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (cap : ∀ t, load X R.jobs t ≤ 1) (Q : Finset (Ranked ι))
    (valid : ∀ q ∈ Q, Ranked.Valid X α a R p q)
    (active : ∀ q ∈ Q, q.Active X t) :
    ∑ q ∈ Q, X.height q.label ≤ 1 := by
  classical
  have hinj : Set.InjOn Ranked.label (Q : Set (Ranked ι)) :=
    fun q hq r hr he => (valid _ hq).unique (valid _ hr) root (active _ hq) (active _ hr) he
  have hsub : Q.image Ranked.label ⊆ R.jobs.filter fun i => X.Active i t := by
    refine image_subset_iff.mpr fun q hq => ?_
    have h := valid q hq
    obtain ⟨P,hp,_,hj⟩ := ancestor h.2.1.node (Nat.zero_le q.depth)
    rw [level_start.mp hp] at hj
    exact mem_filter.mpr ⟨hj h.2.1.job, (h.original (active q hq)).2⟩
  rw [← sum_image hinj]
  exact (width_mono X hsub).trans (cap t)

theorem rank_width (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (cap : ∀ t, load X R.jobs t ≤ 1) (hp : 0 < α) (hf : 2*α ≤ 1) (ha : 0 < a)
    (Q : Finset (Ranked ι)) (valid : ∀ q ∈ Q, Ranked.Valid X α a R p q)
    (node : ∀ q ∈ Q, q.node = U)
    (touch : ∀ q ∈ Q, ∃ t, InUnit (marks X α U) s t ∧ q.Active X t) :
    ∑ q ∈ Q, X.height q.label ≤ 3*(1+2/a) := by
  classical
  let B := tests X α a U s
  let w (q : Ranked ι) (t : ℚ) := if q.Active X t then X.height q.label else 0
  have one (q : Ranked ι) (hq : q ∈ Q) : X.height q.label ≤ ∑ t ∈ B, w q t := by
    obtain ⟨t,hu,hact⟩ := touch q hq
    have eq := node q hq
    rw [← eq] at hu
    obtain ⟨r,hr,hitr⟩ := (valid q hq).test root ha hu hact
    rw [eq] at hr
    refine le_trans (b := w q r) (le_of_eq (ite_eq_left hitr).symm) ?_
    exact single_le_sum (f := w q) (fun u _ => by
      unfold w
      split
      · exact (X.pos _).le
      · exact le_rfl) hr
  have per (t : ℚ) (_ht : t ∈ B) : ∑ q ∈ Q, w q t ≤ 1 := by
    unfold w
    rw [← sum_filter]
    exact ranked_load root cap _ (fun q hq => valid q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2)
  apply (sum_le_sum one).trans
  rw [sum_comm]
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hh : B.card ≤ 2*(⌊2/a⌋₊+1)+1 := tests_card hp hf ha
  have hn : (B.card : ℚ) ≤ 2*((⌊2/a⌋₊ : ℚ)+1)+1 := by exact_mod_cast hh
  linarith [Nat.floor_le (show 0 ≤ 2/a by positivity),show 0 ≤ 2/a by positivity]

theorem Ranked.Valid.convex (h : Ranked.Valid X α a R p q) (ha : 0 < a)
    {r v : ℚ} (ht : t ∈ R.times) (hr : q.Active X r) (hv : q.Active X v)
    (hl : r ≤ t) (hu : t ≤ v) : q.Active X t := by
  obtain ⟨i,d,U,_|V⟩ := q
  · exact ⟨level_convex ha h.2.1.node hr.1 hv.1 ht hl hu,
      active_between X hr.2 hv.2 hl hu⟩
  · exact level_convex ha (level_next.mpr ⟨_,h.2.1.node,h.2.2.2.2.1⟩) hr hv ht hl hu

noncomputable def switch (X : Instance ι) (q : Ranked ι) (t u : ℚ) : ℚ := by
  classical
  exact if q.Active X t ↔ q.Active X u then 0 else X.height q.label

theorem Ranked.Valid.changes (h : Ranked.Valid X α a R p q) (ha : 0 < a)
    {z : ℕ → ℚ} (hz : Monotone z) (inside : ∀ i, z i ∈ R.times) (n : ℕ) :
    ∑ i ∈ range n, switch X q (z i) (z (i+1)) ≤ 2*X.height q.label := by
  classical
  let past := fun j => ∃ k ≤ j, q.Active X (z k)
  let φ := fun j => if q.Active X (z j) then X.height q.label
    else if past j then 2*X.height q.label else 0
  have hp := X.pos q.label
  have aux (j : ℕ) : ∑ i ∈ range j, switch X q (z i) (z (i+1)) ≤ φ j := by
    induction j with
    | zero =>
      rw [sum_range_zero]
      unfold φ
      split_ifs <;> linarith
    | succ i ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      have hm : past i → past (i+1) :=
        fun ⟨k,hk,h⟩ => ⟨k,Nat.le_succ_of_le hk,h⟩
      have h₁ : q.Active X (z i) → past (i+1) := fun hi => ⟨i, Nat.le_succ _, hi⟩
      have h₂ : past i → q.Active X (z (i+1)) → q.Active X (z i) :=
        fun ⟨k,hk,hk'⟩ hi => h.convex ha (inside i) hk' hi (hz hk) (hz (Nat.le_succ _))
      by_cases hi : q.Active X (z i)
      · by_cases hj : q.Active X (z (i+1)) <;> simp [φ,switch,hi,hj,h₁ hi]; linarith
      · by_cases hj : q.Active X (z (i+1))
        · have hn : ¬past i := fun h' => hi (h₂ h' hj)
          simp [φ,switch,hi,hj,hn]
        · by_cases he : past i
          · simp [φ,switch,hi,hj,he,hm he]
          · simp [φ,switch,hi,hj,he]
            split <;> linarith
  apply (aux n).trans
  unfold φ
  split_ifs <;> linarith

/-- Count both endpoints, with the original envelope width. The estimate
also holds for any subsequence of slots and any subset of the requests. -/
theorem rank_changes (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (cap : ∀ t, load X R.jobs t ≤ 1) (hp : 0 < α) (hf : 2*α ≤ 1) (ha : 0 < a)
    (Q : Finset (Ranked ι)) (valid : ∀ q ∈ Q, Ranked.Valid X α a R p q)
    (node : ∀ q ∈ Q, q.node = U)
    (touch : ∀ q ∈ Q, ∃ t, InUnit (marks X α U) s t ∧ q.Active X t)
    {z : ℕ → ℚ} (hz : Monotone z) (inside : ∀ i, z i ∈ R.times) (n : ℕ) :
    ∑ i ∈ range n, ∑ q ∈ Q, switch X q (z i) (z (i+1)) ≤ 6*(1+2/a) := by
  rw [sum_comm]
  apply (sum_le_sum (s := Q) fun q hq => (valid _ hq).changes ha hz inside n).trans
  rw [← mul_sum]
  linarith [rank_width root cap hp hf ha Q valid node touch]

end DSA.Time
