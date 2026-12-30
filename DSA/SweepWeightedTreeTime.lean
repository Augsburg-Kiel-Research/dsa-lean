/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedTree

@[expose] public section

/-!
# Size invariant for the weighted tree traversal

An increase in the unary row counter is paid for by a corresponding
decrease in the number of unprocessed jobs.
-/

namespace DSA.Machine.Tiny.Forest
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.Boxing (Call Item Entry itemCode entryCode callCode split split_time contact touched touched_time groupCode)
open DSA.Machine.Boxing.Stack
open DSA.Machine.Boxing.Outer (Answer resultCode collect_time)

theorem table_strong (p : Core) :
    (table p).1 ≤ p.1.1 + (residue p).length ∧
    (table p).2.length ≤ (residue p).length ∧
    ∀ e ∈ (table p).2, e.1 ∈ residue p ∧ e.2 ≤ p.1.1 + (residue p).length := by
  let q := job p
  have he (ys : List Item) (hp : ys <+: q.2.2.reverse) :
      Strong q ys (ys.foldl (addOne q.1) (q.2.1,[])) := by
    induction ys using List.reverseRecOn with
    | nil => simp [Strong]
    | append_singleton ys i ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact strong_step _ _ _ _ hp (ih ((List.prefix_append _ _).trans hp))
  have hs := he q.2.2.reverse (List.prefix_refl _)
  simp only [Strong,List.length_reverse] at hs
  exact hs

def valid (n : ℕ) (p : Core) :=
  bits paramsCode p.1 + 2*p.2.2.length ≤ 2*n ∧ p.2.1.length + p.2.2.length ≤ n ∧
  (∀ i ∈ p.2.2, bits itemCode i ≤ n) ∧ (∀ e ∈ p.2.1, bits entryCode e ≤ 3*n+1)

theorem initial (p : Core) : valid (bits coreCode p) p := by
  have ha := Cslib.Encoding.length_le_length_encList entryCode p.2.1
  have hj := Cslib.Encoding.length_le_length_encList itemCode p.2.2
  simp only [valid,bits,coreCode,callCode,length_encProd]
  refine ⟨by omega,by omega,fun i hi => ?_,fun e he => ?_⟩
  · have := length_le_encList_of_mem itemCode hi
    omega
  · have := length_le_encList_of_mem entryCode he
    omega

variable {n : ℕ} {p : Core}

theorem split_length (p : Core) : (hit p).length + (unhit p).length = p.2.2.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm (contact (points p)) p.2.2).length_eq

theorem branch_valid (h : valid n p) : valid n (branch p).2 := by
  have hh := split_length p
  have hr : (residue p).length ≤ (hit p).length := List.length_filter_le _ _
  obtain ⟨hc,ha,hi,he⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := table_strong p
  simp only [bits,paramsCode,length_encProd,encUnary_apply,List.length_replicate] at hc
  simp only [valid,branch,List.length_append]
  refine ⟨?_,by omega,fun i hm => hi _ (List.mem_filter.mp hm).1,?_⟩
  · simp only [bits,paramsCode,length_encProd,encUnary_apply,List.length_replicate]
    omega
  · intro e hm
    rcases List.mem_append.mp hm with hm|hm
    · exact he _ hm
    have hu := hi _ (List.mem_filter.mp (List.mem_filter.mp (h₃ _ hm).1).1).1
    have hj := (h₃ _ hm).2
    unfold bits at *
    simp only [entryCode,length_encProd,encUnary_apply,List.length_replicate]
    omega

theorem filter_valid (h : valid n p) (test : Item → Bool) :
    valid n (p.1,p.2.1,p.2.2.filter test) :=
  ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) _).trans h.1,
    (Nat.add_le_add_left (List.length_filter_le _ _) _).trans h.2.1,
    fun _ hi => h.2.2.1 _ (List.mem_filter.mp hi).1,h.2.2.2⟩

def small (x y : Task) := valid (bits coreCode x.2) y.2 ∧
  (y.1 = x.1 ∨ y.1 = [] ∨ ∃ p, valid (bits coreCode x.2) p ∧ y.1 = points p)

theorem child_small (x y : Task) (h : small x y) : ∀ z ∈ children y, small x z := by
  intro z hz
  unfold children at hz
  split at hz
  · contradiction
  split at hz
  · obtain rfl := List.mem_singleton.mp hz
    exact ⟨branch_valid h.1,Or.inr (Or.inr ⟨y.2,h.1,rfl⟩)⟩
  · simp only [dispatch,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨filter_valid h.1 _,Or.inr (Or.inl rfl)⟩
    · exact ⟨filter_valid h.1 _,h.2⟩

theorem core_bound :
    ∃ b, PolyBounded (bits coreCode) b ∧
      ∀ p q, valid (bits coreCode p) q → bits coreCode q ≤ b p := by
  have hn : PolyBounded (bits coreCode) (bits coreCode) := PolyBounded.self
  have h₁ := hn.mul (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hn).add
    (PolyBounded.const 1))).add (PolyBounded.const 1))
  have h₂ := hn.mul (((PolyBounded.const 2).mul hn).add (PolyBounded.const 1))
  refine ⟨_,(((PolyBounded.const 2).mul ((PolyBounded.const 2).mul hn)).add (PolyBounded.const 1)).add
    ((((PolyBounded.const 2).mul h₁).add (PolyBounded.const 1)).add h₂),?_⟩
  intro p q h
  obtain ⟨hu,hl,hj,he⟩ := h
  rw [bits,coreCode,length_encProd,callCode,length_encProd (encList entryCode) (encList itemCode) q.2]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hu)) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (length_encList_le_mul entryCode ((Nat.le_add_right _ _).trans hl) he)) _)
      (length_encList_le_mul itemCode ((Nat.le_add_left _ _).trans hl) hj))

theorem execute_time : ComputableInPolyTime execute code resultCode := by
  obtain ⟨b,hb,hb'⟩ := core_bound
  obtain ⟨f,hf,hf'⟩ := Boxing.Stack.image_bound points_time hb hb'
  have hn : PolyBounded (bits code) (bits code) := PolyBounded.self
  have hs : PolyBounded (bits code) (fun x => bits coreCode x.2) :=
    hn.mono fun _ => length_le_encProd_right _ _ _
  have hm := (((PolyBounded.const 2).mul (hn.add (hf.comp (g := Prod.snd) hs))).add
    (PolyBounded.const 1)).add (hb.comp (g := Prod.snd) hs)
  apply collect_time.comp
  apply Boxing.Stack.visit_time children_time work_time count_time small
    (fun x => ⟨initial x.2,Or.inl rfl⟩) child_small hm
  intro x y h
  rw [bits,code,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) (hb' _ _ h.1)
  rcases h.2 with he | he | ⟨p,hp,he⟩
  · rw [he]
    exact (length_le_encProd_left _ coreCode x).trans (Nat.le_add_right _ _)
  · rw [he,length_encList]; simp
  · rw [he]
    exact (hf' _ _ hp).trans (Nat.le_add_left _ _)

end DSA.Machine.Tiny.Forest
