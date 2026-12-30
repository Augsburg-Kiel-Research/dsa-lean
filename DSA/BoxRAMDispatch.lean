/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFirst

@[expose] public section

/-!
# Compiled job dispatch on ranked input

The read-only input is one pointer followed by the marks in priority
order and a list of endpoint pairs. The pointer is the index of the
first endpoint pair. Each job yields two words in its original order.
-/
namespace DSA.RAM.Dispatch
open Block Box
open Box.Fast (Stable)
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {ms ls rs : List ℚ} {m : ℚ}

def prepare : Cmd :=
  get 5 ▷ get 6 ▷ .atom (.intConst 7 1) ▷ .atom (.intConst 8 0) ▷ .atom (.intConst 9 0)
def finish : Cmd := .atom (.emit 9) ▷ .atom (.emit 8)
def row : Cmd := prepare ▷ inner ▷ finish
def guard : Test 12 := ⟨.less,2,3⟩
def outer : Cmd := .loop guard row

def report (X : Instance ℕ) (ms : List ℚ) (xs : List ℕ) :=
  xs.flatMap fun i => [(pick X i 1 ms:ℤ), (count X i ms:ℤ)]
def tape (l r : ℕ → ℕ) (ms : List ℚ) (xs : List ℕ) : Input :=
  (((1+ms.length:ℕ):ℤ)::(ms.map mark ++ Marks.pairs l r xs).map Int.ofNat).toArray
def main := Recover.start ▷ .atom (.intMove 2 4) ▷ outer
def program := main.program
def amount (W n x : ℕ) := 16*width W + (4*width W + (n+1)*((x+1)*(80*width W)))
def fuel (W n x : ℕ) := timeBound main (amount W n x)

theorem prepare_spec (hs : Base I n a s) (ha : I.size ≤ W)
    (hi : l i ≤ W ∧ r i ≤ W) (ht : Strips.Stream I a (Marks.pairs l r (i::xs))) :
    ∃ t, Exec I prepare s t (24*width W) ∧ Ready I l r n (a+2) i 1 0 0 t ∧
      t.out = s.out ∧ Strips.Stream I (a+2) (Marks.pairs l r xs) := by
  obtain ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,ht⟩ := ht
  obtain ⟨x₁,q₁⟩ := get_spec 5 (by decide) hs h₁ e₁ ha hi.1
  obtain ⟨x₂,q₂⟩ := get_spec 6 (by decide) q₁ h₂ e₂ ha hi.2
  refine ⟨_,(x₁.seq (x₂.seq ((Exec.const I _ 7 1).seq
    ((Exec.const I _ 8 0).seq (Exec.const I _ 9 0))))).weaken ?_,?_,rfl,ht⟩
  · have := two W
    rw [show bits 0 = 1 from rfl,show bits 1 = 2 from rfl]
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [got,Frame.put,Function.update,hs.zero,hs.one,hs.span,hs.size]
    omega

theorem finish_spec (hs : Ready I l r n a i u j k s) (hj : j ≤ W) (hk : k ≤ W) :
    ∃ t, Exec I finish s t (6*width W) ∧ Base I n a t ∧
      t.out = (j:ℤ)::(k:ℤ)::s.out := by
  have h₁ := Exec.emit I s 9
  have h₂ := Exec.emit I (s.send k) 8
  rw [hs.code] at h₁
  rw [show (s.send k).reg 8 = j from hs.num] at h₂
  refine ⟨_,(h₁.seq h₂).weaken ?_,⟨hs.zero,hs.one,hs.addr,hs.span,hs.size⟩,rfl⟩
  have := narrow hj
  have := narrow hk
  have := two W
  omega

theorem outer_spec (hx : Recover.Ranked X l r) (hs : Base I n a s) (ha : I.size ≤ W)
    (hn : n ≤ I.size) (hd : a + 2*xs.length = I.size) (hi : Marks.short l r W xs)
    (hm : Ranked W ms) (hsize : 1+ms.length = n)
    (ht : Strips.Stream I a (Marks.pairs l r xs)) (ht' : Strips.Stream I 1 (ms.map mark)) :
    ∃ t, Exec I outer s t ((xs.length+1)*((ms.length+1)*(80*width W))) ∧
      t.out = (report X ms xs).reverse ++ s.out := by
  induction xs generalizing s a with
  | nil =>
    have hz : a = I.size := by simpa using hd
    have h₀ : guard.eval s = false := by simp [guard,Test.eval,hs.addr,hs.span,hz,compareInt]
    refine ⟨s,(Exec.done h₀).weaken ?_,rfl⟩
    simp only [Test.cost,guard,hs.addr,hs.span,hz,List.length_nil,zero_add,one_mul,Nat.succ_mul]
    have := narrow ha
    have := two W
    omega
  | cons i xs ih =>
    rw [List.length_cons] at hd
    obtain ⟨hg,hc⟩ := counter_test (by omega : a ≤ I.size) hs.addr hs.span
    have hj := hi i List.mem_cons_self
    obtain ⟨v,h₁,hv,ho,ht₁⟩ := prepare_spec hs ha hj ht
    obtain ⟨w,h₂,hw,ho'⟩ := inner_spec hx hv ha hn hsize hj hm
      (by decide) (by decide) (by decide) ht'
    rw [show winner X i 1 0 ms = pick X i 1 ms by simp [winner],zero_add] at hw
    obtain ⟨q,h₃,hq,ho''⟩ := finish_spec hw
      ((count_le X i ms).trans (by omega : ms.length ≤ W)) ((pick_le X i 1 ms).trans (by omega))
    obtain ⟨t,h₄,ho'''⟩ := ih hq (by omega)
      (fun z hz => hi z (List.mem_cons_of_mem _ hz)) ht₁
    refine ⟨t,(Exec.more (hg.mpr (by omega)) (h₁.seq (h₂.seq h₃)) h₄).weaken ?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul (xs.length+1)]
      have := narrow ha
      have := two W
      have he : (ms.length+1)*(80*width W) = 2*((ms.length+1)*(40*width W)) := by ring
      rw [he]
      have := Nat.le_mul_of_pos_left (40*width W) (by omega : 0 < ms.length+1)
      omega
    · rw [ho''',ho'',ho',ho]
      simp [report]

theorem tape_size (l r : ℕ → ℕ) (ms : List ℚ) (xs : List ℕ) :
    (tape l r ms xs).size = 1+ms.length+2*xs.length := by
  simp [tape,Marks.pairs_length]
  omega

theorem raw_spec (hx : Recover.Ranked X l r) (hi : Marks.short l r W xs)
    (hm : Ranked W ms) (ha : 1+ms.length+2*xs.length ≤ W) :
    ∃ t, Exec (tape l r ms xs) main {} t (amount W xs.length ms.length) ∧
      t.out.reverse = report X ms xs := by
  let I := tape l r ms xs
  let n := 1+ms.length
  have he : I.size = n+2*xs.length := tape_size _ _ _ _
  have hn : n ≤ I.size := by omega
  have hw : I.size ≤ W := he.le.trans ha
  have ht : Strips.Stream I n (Marks.pairs l r xs) := by
    simpa [I,tape,n,add_comm 1] using Strips.stream_aux
      ((n:ℤ)::(ms.map mark).map Int.ofNat) [] (Marks.pairs l r xs)
  have ht' : Strips.Stream I 1 (ms.map mark) := by
    simpa [I,tape,n] using Strips.stream_aux [(n:ℤ)]
      ((Marks.pairs l r xs).map Int.ofNat) (ms.map mark)
  obtain ⟨s,h₁,h,ho⟩ := Recover.start_spec (I:=I) (b:=n)
    (by unfold n at *;omega) rfl hw (by omega)
  have h₂ := Exec.move I s 2 4
  rw [h.size] at h₂
  have h₂' := h₂.weaken (show 2*bits (n:ℤ)+1 ≤ 4*width W by
    have := narrow (hn.trans hw)
    have := two W
    omega)
  have hb : Base I n n (s.put 2 n) := by
    constructor <;> simp [Frame.put,Function.update,h.zero,h.one,h.span,h.size]
  obtain ⟨t,h₃,ho'⟩ := outer_spec hx hb hw hn he.symm hi hm rfl ht ht'
  refine ⟨t,(h₁.seq (h₂'.seq h₃)),?_⟩
  rw [ho',show (s.put 2 n).out = [] from ho,List.append_nil,List.reverse_reverse]

theorem program_spec (hx : Recover.Ranked X l r) (hi : Marks.short l r W xs)
    (hm : Ranked W ms) (ha : 1+ms.length+2*xs.length ≤ W) :
    let t := runFor program (tape l r ms xs) (fuel W xs.length ms.length)
    t.status = .halted ∧ result t = report X ms xs ∧ t.time ≤ fuel W xs.length ms.length := by
  obtain ⟨v,hv,he⟩ := raw_spec hx hi hm ha
  have hh := executes hv
  dsimp only at hh
  rw [he] at hh
  exact hh

end DSA.RAM.Dispatch
