/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRowLimit

@[expose] public section

/-!
# A matching upper bound by deleting one depth residue

Between two deleted levels, a connected component lies in the
subtree of a single prefix, with fewer than b levels below it.
The suffix map injects it into the set of words of length below b.
-/

namespace DSA.Join.Binary
open Finset
open scoped Classical

variable {h m b B : ℕ}

def stagger (b : ℕ) : Removal m := fun w r => w.length % b = r.val % b

theorem ceiling_depth (hb : 1 ≤ b) (r n : ℕ) :
    ∃ U, n ≤ U ∧ U < n+b ∧ U % b = r % b := by
  have hh := Nat.mod_add_div n b
  have hl := Nat.mod_lt n hb
  have hr := Nat.mod_lt r hb
  by_cases he : n%b ≤ r%b
  · exact ⟨r%b+b*(n/b),by omega,by omega,by simp⟩
  · exact ⟨r%b+b*(n/b)+b,by omega,by omega,by simp⟩

theorem floor_depth (_hb : 1 ≤ b) (U n : ℕ) (he : n+1 = U+1-b) :
    n % b = U % b := by
  have hh : U = n+b := by omega
  rw [hh,Nat.add_mod_right]

theorem same_prefix {v w : Word} {d : ℕ} (he : (span v).cross (span w))
    (hv : d ≤ v.length) (hw : d ≤ w.length) : v.take d = w.take d := by
  rcases (crossing _ _).mp he with ⟨c,rfl⟩|⟨c,rfl⟩
  · exact List.take_append_of_le_length hw
  · exact (List.take_append_of_le_length hv).symm

theorem between {u v : Word} (r : Fin m) (hb : 1 ≤ b)
    {U : ℕ} (hl : u.length ≤ U) (hu : U < u.length+b) (hm : U % b = r.val % b)
    (hr : Reach (survives h (stagger b) r) u v) :
    U+1-b ≤ v.length ∧ v.length < U ∧ v.take (U+1-b) = u.take (U+1-b) := by
  induction hr with
  | here hs =>
    have hn : u.length ≠ U := fun he => hs.2 (by rw [stagger,he,hm])
    exact ⟨by omega,by omega,rfl⟩
  | @step v w hr he hw ih =>
    have hs : (w.length+1 = v.length ∨ v.length+1 = w.length) := by
      rcases (crossing _ _).mp he with ⟨c,rfl⟩|⟨c,rfl⟩ <;> simp
    have hn : w.length ≠ U := fun he => hw.2 (by rw [stagger,he,hm])
    have hd : w.length+1 ≠ U+1-b :=
      fun he => hw.2 ((floor_depth hb U w.length he).trans hm)
    have hh : U+1-b ≤ w.length := by omega
    exact ⟨hh,by omega,(same_prefix he ih.1 hh).symm.trans ih.2.2⟩

theorem stagger_small (hb : 1 ≤ b) (hp : 2^b ≤ B+1) :
    Small h B (stagger b : Removal m) := by
  intro r u
  obtain ⟨U,hl,hu,hm⟩ := ceiling_depth hb r.val u.length
  let d := U+1-b
  let C := component h (survives h (stagger b) r) u
  have hh (v) (hv : v ∈ C) := between r hb hl hu hm (mem_filter.mp hv).2
  have hs : ∀ v ∈ C, v.drop d ∈ trees b := by
    intro v hv
    have := (hh v hv).2.1
    rw [mem_trees,List.length_drop]
    unfold d
    omega
  have hi : Set.InjOn (fun v : Word => v.drop d) (C : Set Word) := by
    intro i hi j hj he
    have ht : i.take d = j.take d := (hh i hi).2.2.trans (hh j hj).2.2.symm
    exact (List.take_append_drop d i).symm.trans
      ((congrArg₂ List.append ht he).trans (List.take_append_drop d j))
  exact (card_le_card_of_injOn _ hs hi).trans (by have := trees_count b; omega)

theorem few_charged (h m : ℕ) (_hb : 1 ≤ b) (t : ℚ) :
    (charged h (stagger b : Removal m) t).card ≤ (2*h+1)*(m/b+1) := by
  let f (i : Job h m) := (i.1,i.2.val/b)
  let A := univ.filter (fun v : Node h => (span v.val).active t)
  let C := charged h (stagger b : Removal m) t
  have hs : ∀ i ∈ C, f i ∈ A ×ˢ range (m/b+1) := by
    intro i hi
    have hh : i.2.val/b ≤ m/b := Nat.div_le_div_right i.2.isLt.le
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩,
      mem_range.mpr (Nat.lt_succ_of_le hh)⟩
  have hi : Set.InjOn f (C : Set (Job h m)) := by
    intro i hi j hj he
    have hx : i.1 = j.1 := congrArg (fun x : Node h × ℕ => x.1) he
    have hd : i.2.val/b = j.2.val/b := congrArg (fun x : Node h × ℕ => x.2) he
    have hl := (mem_filter.mp hi).2.2
    have hr := (mem_filter.mp hj).2.2
    unfold stagger at hl hr
    rw [hx,hr] at hl
    have hh := Nat.mod_add_div i.2.val b
    rw [hd,← hl,Nat.mod_add_div] at hh
    exact Prod.ext hx (Fin.ext hh.symm)
  apply (card_le_card_of_injOn f hs hi).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (simultaneous _ _)

theorem stagger_cost (h : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) (t : ℚ) :
    loss h hm (stagger b) t ≤ 1/(b:ℚ) + 1/(m:ℚ) := by
  have hp : (0:ℚ) < pieces h m := by exact_mod_cast pieces_pos h hm
  have hd : (0:ℚ) < ((2*h+1:ℕ):ℚ) := by positivity
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m from hm)
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b from hb)
  rw [loss_eq]
  calc
    _ ≤ (((2*h+1)*(m/b+1):ℕ):ℚ)/(pieces h m:ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (few_charged h m hb t)) hp.le
    _ = (((m/b:ℕ):ℚ)+1)/m := by
      rw [pieces,Nat.cast_mul,Nat.cast_mul,mul_comm, mul_div_mul_right _ _ hd.ne']
      simp
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add_left
      rw [div_le_div_iff₀ hm' hb',one_mul]
      exact_mod_cast Nat.div_mul_le_self m b

theorem matching_order (h : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∃ del : Removal m, Small h B del ∧
      ∀ t, loss h hm del t ≤ 1/(Nat.log 2 (B+1):ℚ) + 1/(m:ℚ) := by
  have hb : 1 ≤ Nat.log 2 (B+1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : B+1 ≠ 0)).mpr (by simp; omega)
  exact ⟨stagger _,stagger_small hb (Nat.pow_log_le_self _ (by omega)),stagger_cost h hm hb⟩

end DSA.Join.Binary
