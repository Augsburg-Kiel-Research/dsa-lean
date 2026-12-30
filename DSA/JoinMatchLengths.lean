/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchProgram

@[expose] public section

/-!
# Size invariants for the matching algorithm

No new vertex label can be introduced on either pass. The
backward pass inserts at most two edges per instruction, even
when run on an arbitrary list unrelated to a contraction.
-/

namespace DSA.Join.Matchings.Code

variable {α : Type} [DecidableEq α] {f : α → Prop} {P Q : Pairs α} {a : α}
    {e : Edge α} {v : Edit α}

def Good (f : α → Prop) (e : Edge α) := f e.1 ∧ f e.2
def All (f : α → Prop) (P : Pairs α) := ∀ e ∈ P, Good f e
def Valid (f : α → Prop) (v : Edit α) := Good f v.1 ∧ Good f v.2

omit [DecidableEq α] in
theorem cons_good (he : Good f e) (hp : All f P) : All f (e::P) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact he
  · exact hp _ hu

theorem replace_good (hp : All f P) (hq : All f Q) (e : Edge α) :
    All f (replace P e Q) := by
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · exact hp _ (List.mem_of_mem_take hu)
  rcases List.mem_append.mp hu with hu|hu
  · exact hq _ hu
  · exact hp _ (List.mem_of_mem_drop hu)

theorem replace_length (P Q : Pairs α) (e : Edge α) :
    (replace P e Q).length ≤ P.length + Q.length := by
  simp [replace]
  omega

theorem rest_good (hp : All f P) (a : α) : All f (rest a P) :=
  replace_good hp (by simp [All]) _

theorem rest_length (P : Pairs α) (a : α) : (rest a P).length ≤ P.length :=
  replace_length P [] _

theorem partner_good (hp : All f P) (ha : f a) : f (partner a P) := by
  have he : Good f (chosen a P) := by
    unfold chosen
    cases hh : P.filter (touch a) with
    | nil => exact ⟨ha,ha⟩
    | cons x ys =>
      exact hp _ (List.mem_filter.mp (show x ∈ P.filter (touch a) by rw [hh]; simp)).1
  unfold partner
  split
  · exact he.2
  · exact he.1

theorem instruction_good (hp : All f P) (he : Good f e) : Valid f (instruction P e) :=
  ⟨he,partner_good hp he.1,partner_good (rest_good hp _) he.2⟩

theorem advance_good (hp : All f P) (he : Good f e) : All f (advance P e) := by
  dsimp only [advance]
  split
  · exact rest_good hp _
  · exact cons_good (instruction_good hp he).2 (rest_good (rest_good hp _) _)

theorem advance_length (P : Pairs α) (e : Edge α) : (advance P e).length ≤ P.length+1 := by
  have := rest_length P e.1
  have := rest_length (rest e.1 P) e.2
  dsimp only [advance]
  split
  · omega
  · rw [List.length_cons]; omega

theorem write_good (hp : All f P) (hv : Valid f v) : All f (write P v) := by
  dsimp only [write]
  split
  · exact cons_good hv.1 hp
  · split
    · apply replace_good hp
      exact cons_good ⟨hv.2.1,hv.1.1⟩ (cons_good ⟨hv.1.2,hv.2.2⟩ (by simp [All]))
    · apply replace_good hp
      exact cons_good ⟨hv.2.2,hv.1.2⟩ (cons_good ⟨hv.1.1,hv.2.1⟩ (by simp [All]))

theorem write_length (P : Pairs α) (v : Edit α) : (write P v).length ≤ P.length+2 := by
  dsimp only [write]
  split
  · simp
  · split <;> exact replace_length _ _ _

end DSA.Join.Matchings.Code
