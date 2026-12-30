/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallCallTime

@[expose] public section

/-!
# Comparing traversals with the two-ledger recursion

The traversal appends ledger entries and ordinary boxes in preorder.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
namespace Walk
open Box.Fine (jobs names)

def combine (a b : Answer) : Answer := (a.1 ++ b.1,a.2 ++ b.2)

theorem collect_add (a b : List Answer) : collect (a ++ b) = combine (collect a) (collect b) := by
  simp [collect,combine]

def Trace (q : Task) (limit : ℕ) (out : Answer) : Prop :=
  ∀ (root : Task) (tail : List Task) (prev : List Answer), ∃ k ≤ limit, ∃ l,
    Stack.run children work root k (q::tail,prev) = (tail,prev ++ l) ∧ collect l = out

variable {q a b : Task} {u v : Answer} {k i j : ℕ}

theorem Trace.leaf (h : children q = []) (hk : 1 ≤ k) : Trace q k (work q) := by
  intro root tail prev
  refine ⟨1,hk,[work q],?_,?_⟩
  · rw [Stack.run_cons,h]
    rfl
  · simp [collect]

theorem Trace.one (h : children q = [a]) (hu : Trace a i u) (hk : i+1 ≤ k) :
    Trace q k (combine (work q) u) := by
  intro root tail prev
  obtain ⟨n,hn,l,hl,he⟩ := hu root tail (prev ++ [work q])
  refine ⟨n+1,by omega,[work q] ++ l,?_,?_⟩
  · rw [Stack.run_cons,h,List.singleton_append,hl,List.append_assoc]
  · rw [collect_add,he]
    simp [collect]

theorem Trace.two (h : children q = [a,b]) (hw : work q = ([],[]))
    (hu : Trace a i u) (hv : Trace b j v) (hk : i+j+1 ≤ k) :
    Trace q k (combine u v) := by
  intro root tail prev
  obtain ⟨m,hm,l,hl,he⟩ := hu root (b::tail) (prev ++ [work q])
  obtain ⟨n,hn,r,hr,hf⟩ := hv root tail ((prev ++ [work q]) ++ l)
  refine ⟨m+n+1,by omega,[work q] ++ (l ++ r),?_,?_⟩
  · rw [Stack.run_cons,h,Stack.run_add,List.cons_append,List.singleton_append,hl,hr,
      List.append_assoc,List.append_assoc]
  · rw [collect_add,collect_add,he,hf,hw]
    simp [collect,combine]

theorem Trace.execute_eq (h : Trace q k u) (hk : k ≤ count q) : execute q = u := by
  obtain ⟨n,hn,l,hl,he⟩ := h q [] []
  unfold execute Stack.visit
  rw [← Nat.add_sub_of_le (hn.trans hk),Stack.run_add,hl,Stack.run_empty]
  exact he

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)


def answer (o : Box.Fine.Output ι) : Answer :=
  (encLedger X tag o.1,o.2.map (List.map (item X tag)))

def core (b s : ℕ) (P Q : Ledger ι) (xs : List ι) : Core :=
  ((b,s),(encLedger X tag P,encLedger X tag Q),xs.map (item X tag))

theorem answer_append (u v : Box.Fine.Output ι) :
    answer X tag (Box.Fine.append u v) = combine (answer X tag u) (answer X tag v) := by
  simp only [answer,Box.Fine.append,combine,List.map_append,encLedger_append]

theorem job_map (P : Ledger ι) :
    jobs (encLedger X tag P) = (jobs P).map (item X tag) := by
  simp [jobs,encLedger,List.map_map,Function.comp_def]

theorem name_map (P : Ledger ι) :
    names (encLedger X tag P) = (names P).map (item X tag) := by
  simp [names,encLedger,List.map_map,Function.comp_def]

theorem project_core (b s : ℕ) (P Q : Ledger ι) (xs : List ι) :
    project (core X tag b s P Q xs) = Outer.core X tag b s (jobs (P++Q)) xs (fun _ => 0) := by
  simp only [project,core,old,← encLedger_append,job_map,List.map_map]
  rfl

theorem items_core (b s : ℕ) (P Q : Ledger ι) (xs : List ι) :
    items (core X tag b s P Q xs) = (jobs (P++Q) ++ xs).map (item X tag) := by
  simp only [items,core,old,← encLedger_append,job_map,List.map_append]

theorem live_core (b s : ℕ) (P Q : Ledger ι) (j : ι) (ys : List ι) :
    live (core X tag b s P Q (j::ys)) =
      (Box.Fine.live X (X.start j) P).map (item X tag) := by
  unfold live core
  simp only [Box.Fine.live,← name_map,encLedger,List.filter_map,Function.comp_def,
    Outer.firstStart,List.map_cons,List.headD_cons,show (item X tag j).1.1 = X.start j from rfl,
    Prod.map_fst,Median.active_item]

theorem item_inj : Function.Injective (item X tag) :=
  fun _ _ he => tag.injective (congrArg Prod.snd he)

variable [DecidableEq ι]

theorem vacant_map (b : ℕ) (xs : List ι) :
    Box.Fine.vacant b (xs.map (item X tag)) =
      (Box.Fine.vacant b xs).map (item X tag) := by
  simp only [Box.Fine.vacant,List.dedup_map_of_injective (item_inj X tag),
    List.flatMap_map,List.map_flatMap,List.map_replicate,List.count_map_of_injective _ _ (item_inj X tag)]

theorem slots_core (b s : ℕ) (P Q : Ledger ι) (j : ι) (ys : List ι) :
    slots (core X tag b s P Q (j::ys)) =
      (Box.Fine.vacant b (Box.Fine.live X (X.start j) P)).map (item X tag) := by
  rw [slots,live_core,vacant_map]
  rfl

end Walk
end DSA.Machine.Boxing.Fine
