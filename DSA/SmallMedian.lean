/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallTape

@[expose] public section

/-!
# Vacancy lists in a balanced traversal

The two children receive the same suffix of the remaining list. Neither
the marked-slot task nor its vacancy list increases in encoded size.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)

namespace MedianPass

abbrev Task := Median.Task × List Item
def code := encProd Median.code (encList itemCode)

def children (p : Task) := (Median.children p.1).map fun child =>
  (child,p.2.drop (limit p.1.1))

def work (p : Task) : Ledger Item :=
  if p.1.2.1.isEmpty then [] else
    fill ((p.1.1,(Median.work p.1).1),p.2.take (limit p.1.1))

def count (p : Task) := Median.count p.1

def execute (p : Task) := (Stack.visit children work count p).flatten

theorem children_time : ComputableInPolyTime children code (encList code) := by
  have hp := id' (encIn := code)
  have hr := drop_time hp.snd' (limit_time.comp hp.fst'.fst')
  exact mapWith ((snd _ _).prod (fst _ _)) hr (Median.children_time.comp hp.fst')

theorem work_time : ComputableInPolyTime work code ledgerCode := by
  have hp := id' (encIn := code)
  have hr := take_time hp.snd' (limit_time.comp hp.fst'.fst')
  have hw := (Median.work_time.comp hp.fst').fst'
  exact ((listIsEmpty (encA := encRat)).comp hp.fst'.snd'.fst').ite (const [])
    (fill_time.comp ((hp.fst'.fst'.prod hw).prod hr))

theorem count_time : ComputableInPolyTime count code encUnary :=
  Median.count_time.comp (fst _ _)

theorem child_size (p : Task) : ∀ q ∈ children p, Stack.bits code q ≤ Stack.bits code p := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have hh := Median.child_size p.1 r hr
  have ht := Stack.sublist_size itemCode (List.drop_sublist (limit p.1.1) p.2)
  simp only [Stack.bits,code,length_encProd] at hh ht ⊢
  omega

theorem execute_time : ComputableInPolyTime execute code ledgerCode :=
  (flatten pairCode).comp (Stack.visit_time children_time work_time count_time
    (fun p q => Stack.bits code q ≤ Stack.bits code p) (fun _ => le_rfl)
    (fun _ p h q hq => (child_size p q hq).trans h) PolyBounded.self (fun _ _ h => h))

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b : ℕ} (s : ℕ)

def task (b : ℕ) (ms : List ℚ) (xs r : List ι) : Task :=
  (Median.task X tag s b ms xs,r.map (item X tag))

theorem children_task {ms rs : List ℚ} {m : ℚ} (xs r : List ι)
    (hd : ms.drop (ms.length/2) = m::rs) :
    let rem := xs.filter (fun i => !Box.active X m i)
    let free := r.drop (limit (b,s))
    children (task X tag s b ms xs r) =
      [task X tag s b (ms.take (ms.length/2)) (rem.filter (Box.before X m)) free,
       task X tag s b rs (rem.filter (fun i => !Box.before X m i)) free] := by
  simp only [children,task,Median.children_task X tag s xs hd,List.map_cons,List.map_nil,
    List.map_drop]
  rfl

theorem work_task (hb : 0 < b) {ms rs : List ℚ} {m : ℚ} (xs r : List ι)
    (hd : ms.drop (ms.length/2) = m::rs) :
    work (task X tag s b ms xs r) =
      encLedger X tag (Box.Fine.fill X b s (r.take (limit (b,s)))
        (Box.cohort X b s (xs.filter (Box.active X m))).residual) := by
  have hn : ms.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; simp at hd)
  rw [work,task,Median.work_task X tag s hb xs hd,← fill_spec X tag hb]
  simp only [Median.task,hn,Bool.false_eq_true,↓reduceIte,List.map_take,represent]

theorem traversal (hb : 0 < b) (root : Task) (d : ℕ) {ms : List ℚ} (hlen : ms.length < 2 ^ d)
    (xs r : List ι) (tail : List Task) (prev : List (Ledger Item)) :
    ∃ gs, Stack.run children work root (2*ms.length+1) (task X tag s b ms xs r :: tail,prev) =
      (tail,prev ++ gs) ∧ gs.flatten = encLedger X tag (Box.Fine.layers X b s d ms xs r) := by
  induction d generalizing ms xs r tail prev with
  | zero =>
    have he : ms = [] := by simpa using hlen
    subst ms
    exact ⟨[[]],rfl,rfl⟩
  | succ d ih =>
    rw [Box.Fine.layers]
    cases hd : ms.drop (ms.length/2) with
    | nil =>
      have he : ms = [] :=
        List.length_eq_zero_iff.mp (by have := List.drop_eq_nil_iff.mp hd; omega)
      subst ms
      exact ⟨[[]],rfl,rfl⟩
    | cons m rs =>
      let ls := ms.take (ms.length/2)
      let rem := xs.filter (fun i => !Box.active X m i)
      let free := r.drop (limit (b,s))
      let mid := Box.Fine.fill X b s (r.take (limit (b,s)))
        (Box.cohort X b s (xs.filter (Box.active X m))).residual
      let lo := rem.filter (Box.before X m)
      let hi := rem.filter (fun i => !Box.before X m i)
      have hl : ls.length = ms.length/2 := by simp [ls]; omega
      have hr := congrArg List.length hd
      rw [List.length_drop,List.length_cons] at hr
      rw [pow_succ] at hlen
      obtain ⟨u,hu,hu'⟩ := ih (ms := ls) (by omega) lo free (task X tag s b rs hi free :: tail)
        (prev ++ [encLedger X tag mid])
      obtain ⟨v,hv,hv'⟩ := ih (ms := rs) (by omega) hi free tail ((prev ++ [encLedger X tag mid]) ++ u)
      refine ⟨[encLedger X tag mid] ++ (u ++ v),?_,?_⟩
      · rw [Stack.run_cons,children_task X tag s xs r hd,work_task X tag s hb xs r hd,
          show 2*ms.length = (2*ls.length+1)+(2*rs.length+1) by omega,Stack.run_add]
        change Stack.run children work root _ (Stack.run children work root _
          (task X tag s b ls lo free :: task X tag s b rs hi free :: tail,prev ++ [encLedger X tag mid])) = _
        rw [hu,hv,List.append_assoc,List.append_assoc]
      · simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
          hu',hv',encLedger_append]
        rfl

theorem execute_spec (hb : 0 < b) (d : ℕ) {ms : List ℚ} (hlen : ms.length < 2 ^ d)
    (xs r : List ι) : execute (task X tag s b ms xs r) =
      encLedger X tag (Box.Fine.layers X b s d ms xs r) := by
  obtain ⟨gs,hg,h⟩ := traversal X tag s hb (task X tag s b ms xs r) d hlen xs r [] []
  unfold execute Stack.visit
  rw [show count (task X tag s b ms xs r) = 2*ms.length+1 from rfl,hg]
  exact h

end MedianPass
end DSA.Machine.Boxing.Fine
