/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCatalog

@[expose] public section

/-!
# Verification of the queue keys and original suppliers
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

variable {P : Plan} {xs : Chain} {i j : Item} {n : ℕ} {e f : Link} {o v : Out}

theorem Good.aligned_real (h : Good P xs) (he : e ∈ subsetLinks P xs i)
    (hf : f ∈ subsetLinks P xs j) : Aligned (real P xs n i e) (real P xs n j f) := by
  intro hk hl
  by_contra ht
  have ha := h.real_origin (n := n) he
  have hb := h.real_origin (n := n) hf
  have hh := ha.touch hb ⟨hl.trans hb.valid,hb.valid.trans (lt_of_not_ge ht)⟩
  have hi := mem_group.mp ((h.cover i).source_mem he)
  have hj := mem_group.mp ((h.cover j).source_mem hf)
  have hk₁ : block P (cell P xs i) = block P (cell P xs j) :=
    Nat.succ.inj (congrArg (fun z : Tag => z.2.1) hk)
  have hk₂ : e.1 = f.1 := congrArg (fun z : Tag => z.2.2) hk
  have hu := shared_block h.pos h.nodup h.sound hi.1 hj.1 hh
    (by rw [hi.2, hj.2, hk₁])
  have hg := cohort_eq (hi.2.symm.trans (hu.trans hj.2))
  have hl' : subsetLinks P xs i = subsetLinks P xs j :=
    congrArg (fun c => links c (denom P)) hg
  change left (subsetLinks P xs i) e < left (subsetLinks P xs j) f at hl
  change ¬ right (subsetLinks P xs i) e ≤ right (subsetLinks P xs j) f at ht
  rw [← hl'] at hl ht
  exact ht (ordered_right he hk₂ hl)

theorem Good.separate_real (h : Good P xs) (he : e ∈ subsetLinks P xs i)
    (hf : f ∈ subsetLinks P xs j) : Separate (real P xs n i e) (real P xs n j f) := by
  intro _ hk
  change source e = source f at hk
  have hi := (mem_group.mp ((h.cover i).source_mem he)).2
  have hj := (mem_group.mp ((h.cover j).source_mem hf)).2
  rw [hk] at hi
  have hu := hi.symm.trans hj
  have hl : subsetLinks P xs i = subsetLinks P xs j :=
    congrArg (fun c => links c (denom P)) (cohort_eq hu)
  rw [← hl] at hf
  have h' := List.inj_on_of_nodup_map (h.cover i).supplies he hf hk
  rw [real,real,hl,hu,h']

theorem Good.level_origin (h : Good P xs) (ho : o ∈ level P xs n) :
    Origin xs o ∧ Small P (n+1) o ∧ (key o).1 = n ∧ owner o ∉ next P xs := by
  rcases List.mem_append.mp ho with hr | hv
  · obtain ⟨i,_,e,he,rfl⟩ := mem_ordinary.mp hr
    exact ⟨h.real_origin he,h.real_small he,rfl,
      short_not_next (mem_group.mp ((h.cover i).source_mem he)).1⟩
  obtain ⟨i,hi,j,hj,hf,rfl⟩ := mem_copies.mp hv
  exact ⟨h.virt_origin hi hj hf,h.virt_small _ _,rfl,fun hn => disjoint h.sound hn hj⟩

theorem Good.level_aligned (h : Good P xs) (ho : o ∈ level P xs n) (hv : v ∈ level P xs n) :
    Aligned o v := by
  rcases List.mem_append.mp ho with hr | hs <;> rcases List.mem_append.mp hv with ht | hu
  · obtain ⟨i,_,e,he,rfl⟩ := mem_ordinary.mp hr
    obtain ⟨j,_,f,hf,rfl⟩ := mem_ordinary.mp ht
    exact h.aligned_real he hf
  · obtain ⟨i,_,e,_,rfl⟩ := mem_ordinary.mp hr
    obtain ⟨j,_,k,_,_,rfl⟩ := mem_copies.mp hu
    simp [Aligned,key,real,replica]
  · obtain ⟨i,_,k,_,_,rfl⟩ := mem_copies.mp hs
    obtain ⟨j,_,e,_,rfl⟩ := mem_ordinary.mp ht
    simp [Aligned,key,real,replica]
  · obtain ⟨i,hi,k,_,_,rfl⟩ := mem_copies.mp hs
    obtain ⟨j,hj,l,_,_,rfl⟩ := mem_copies.mp hu
    intro _ hl
    change start (window P xs i) < start (window P xs j) at hl
    change stop (window P xs i) ≤ stop (window P xs j)
    by_contra hh
    have hg := h.sound
    have he := win_eq hi hj ⟨hl.trans (win_valid hg hj),(win_valid hg hj).trans (lt_of_not_ge hh)⟩
    exact hl.ne (congrArg start he)

theorem Good.level_separate (h : Good P xs) (ho : o ∈ level P xs n) (hv : v ∈ level P xs n) :
    Separate o v := by
  rcases List.mem_append.mp ho with hr | hs <;> rcases List.mem_append.mp hv with ht | hu
  · obtain ⟨i,_,e,he,rfl⟩ := mem_ordinary.mp hr
    obtain ⟨j,_,f,hf,rfl⟩ := mem_ordinary.mp ht
    exact h.separate_real he hf
  · obtain ⟨i,_,e,he,rfl⟩ := mem_ordinary.mp hr
    obtain ⟨j,_,k,hk,_,rfl⟩ := mem_copies.mp hu
    intro _ hh
    change source e = k at hh
    exact (short_not_long (mem_group.mp ((h.cover i).source_mem he)).1 (hh ▸ hk)).elim
  · obtain ⟨i,_,k,hk,_,rfl⟩ := mem_copies.mp hs
    obtain ⟨j,_,e,he,rfl⟩ := mem_ordinary.mp ht
    intro _ hh
    change k = source e at hh
    exact (short_not_long (mem_group.mp ((h.cover j).source_mem he)).1 (hh ▸ hk)).elim
  · obtain ⟨i,hi,k,_,_,rfl⟩ := mem_copies.mp hs
    obtain ⟨j,hj,l,_,_,rfl⟩ := mem_copies.mp hu
    intro h₁ h₂
    change k = l at h₂
    rw [win_eq hi hj h₁,h₂]

def listOut (P : Plan) : ℕ → Chain → List Out
  | 0, _ => []
  | n+1, xs => level P xs n ++ listOut P n (next P xs)

theorem Good.catalog (h : Good P xs) (n : ℕ) : Catalog P xs n (listOut P n xs) := by
  induction n generalizing xs with
  | zero => constructor <;> simp [listOut]
  | succ n ih =>
    rw [listOut]
    have h' := ih (h.sub (next_sub P xs))
    have noLevel (o) (ho : o ∈ level P xs n) (v) (hv : v ∈ listOut P n (next P xs)) :
        key o ≠ key v ∧ owner o ≠ owner v := by
      obtain ⟨_,_,hl,hn⟩ := h.level_origin ho
      refine ⟨fun hk => ?_,fun hg => hn (hg ▸ (h'.origin v hv).from_list)⟩
      rw [hk] at hl
      exact (h'.bound _ hv).level.ne hl
    constructor
    · intro o ho
      rcases List.mem_append.mp ho with hg | hg
      · exact (h.level_origin hg).1
      exact (h'.origin o hg).sub (next_sub _ _).subset
    · intro o ho
      rcases List.mem_append.mp ho with hg | hg
      · exact (h.level_origin hg).2.1
      have hh := h'.bound o hg
      exact ⟨hh.level.trans (Nat.lt_succ_self _),hh.bucket,hh.rank,hh.bin⟩
    · intro o ho v hv
      rcases List.mem_append.mp ho with ha | hb <;> rcases List.mem_append.mp hv with hc | hd
      · exact h.level_aligned ha hc
      · exact fun he => ((noLevel o ha v hd).1 he).elim
      · exact fun he => ((noLevel v hc o hb).1 he.symm).elim
      · exact h'.align _ hb _ hd
    · intro o ho v hv
      rcases List.mem_append.mp ho with ha | hb <;> rcases List.mem_append.mp hv with hc | hd
      · exact h.level_separate ha hc
      · exact fun _ he => ((noLevel o ha v hd).2 he).elim
      · exact fun _ he => ((noLevel v hc o hb).2 he.symm).elim
      · exact h'.unique _ hb _ hd

end DSA.Queue.Layer
