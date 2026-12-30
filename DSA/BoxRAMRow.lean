/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMInner

@[expose] public section

/-!
# Saving and restoring the inherited-list cursor

Both lists share the read-only input. The saved position lives in
register 5 throughout each inner scan.
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}
variable {f : Bits}

def prepare : Cmd :=
  get 6 ▷ get 7 ▷ .atom (.intMove 5 2) ▷ .atom (.intConst 2 1) ▷
  .atom (.intConst 10 0) ▷ .atom (.intConst 11 0)

def finish : Cmd := .atom (.emit 10) ▷ .atom (.emit 11) ▷ .atom (.intMove 2 5)

theorem prepare_spec (hs : Base I n a s) (ha : I.size ≤ W) (hu : a+2 ≤ I.size)
    (he : l e ≤ W ∧ r e ≤ W) (ht : Strips.Stream I a (pairs l r (e::ys))) :
    ∃ t, Exec I prepare s t (32*width W) ∧ Ready I l r n 1 (a+2) e zero t ∧
      t.out = s.out ∧ Strips.Stream I (a+2) (pairs l r ys) := by
  obtain ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,ht⟩ := ht
  obtain ⟨x₁,q₁⟩ := get_spec 6 (by decide) hs h₁ e₁ ha he.1
  obtain ⟨x₂,q₂⟩ := get_spec 7 (by decide) q₁ h₂ e₂ ha he.2
  have x₃ := Exec.move I (got (got s a (l e) 6) (a+1) (r e) 7) 5 2
  rw [q₂.addr,show a+1+1=a+2 by omega] at x₃
  refine ⟨_,(x₁.seq (x₂.seq (x₃.seq ((Exec.const I _ 2 1).seq
    ((Exec.const I _ 10 0).seq (Exec.const I _ 11 0)))))).weaken ?_,?_,rfl,ht⟩
  · have := narrow (hu.trans ha)
    have := two W
    rw [show bits 0 = 1 from rfl,show bits 1 = 2 from rfl]
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [got,Frame.put,Function.update,hs.zero,hs.one,hs.span,hs.size,zero]

theorem finish_spec (hs : Ready I l r n a u e f s) (hu : u ≤ W) :
    ∃ t, Exec I finish s t (12*width W) ∧ Base I n u t ∧
      t.out = f.words.reverse ++ s.out := by
  let v := s.send f.used.toNat
  let w := v.send f.varies.toNat
  have h₁ := Exec.emit I s 10
  have h₂ := Exec.emit I v 11
  have h₃ := Exec.move I w 2 5
  rw [hs.used] at h₁
  rw [show v.reg 11 = f.varies.toNat from hs.varies] at h₂
  rw [show w.reg 5 = u from hs.saved] at h₃
  refine ⟨_,(h₁.seq (h₂.seq h₃)).weaken ?_,?_,rfl⟩
  · have he (b : Bool) : bits b.toNat ≤ 2 := by cases b <;> decide
    have := he f.used
    have := he f.varies
    have := narrow hu
    have := two W
    omega
  · constructor <;> simp [w,v,Frame.send,Frame.put,Function.update,hs.zero,hs.one,hs.span,hs.size]

def row : Cmd := prepare ▷ inner ▷ finish
def guard : Test 12 := ⟨.less,2,3⟩
def outer : Cmd := .loop guard row

def rowCost (W x : ℕ) := 52*width W + (x+1)*(48*width W)

theorem outer_spec (hs : Base I n a s) (ha : I.size ≤ W) (hn : n ≤ I.size)
    (hd : a + 2*ys.length = I.size) (hx : short l r W xs) (hy : short l r W ys)
    (hm : 1 + 2*xs.length = n)
    (ht : Strips.Stream I a (pairs l r ys)) (ht' : Strips.Stream I 1 (pairs l r xs)) :
    ∃ t, Exec I outer s t ((ys.length+1)*rowCost W xs.length) ∧
      t.out = (report l r xs ys).reverse ++ s.out := by
  induction ys generalizing s a with
  | nil =>
    have hz : a = I.size := by simpa using hd
    have h₀ : guard.eval s = false := by simp [guard,Test.eval,hs.addr,hs.span,hz,compareInt]
    refine ⟨s,(Exec.done h₀).weaken ?_,rfl⟩
    simp only [Test.cost,guard,hs.addr,hs.span,hz,List.length_nil,zero_add,one_mul,rowCost]
    have := narrow ha
    have := two W
    omega
  | cons e ys ih =>
    rw [List.length_cons] at hd
    have hu : a+2 ≤ I.size := by omega
    obtain ⟨hg,hc⟩ := counter_test (by omega : a ≤ I.size) hs.addr hs.span
    have he := hy e List.mem_cons_self
    obtain ⟨v,h₁,hv,ho,ht₁⟩ := prepare_spec hs ha hu he ht
    obtain ⟨w,h₂,hw,ho'⟩ := inner_spec hv ha hn hm he hx ht'
    obtain ⟨q,h₃,hq,ho''⟩ := finish_spec hw (hu.trans ha)
    obtain ⟨t,h₄,ho'''⟩ := ih hq (by omega)
      (fun i hi => hy i (List.mem_cons_of_mem _ hi)) ht₁
    refine ⟨t,(Exec.more (hg.mpr (by omega)) (h₁.seq (h₂.seq h₃)) h₄).weaken ?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul (ys.length+1)]
      have := narrow ha
      have := two W
      unfold rowCost
      omega
    · have h₀ : zero.join (status l r e xs) = status l r e xs := by simp [zero,Bits.join]
      rw [ho''',ho'',ho',ho,h₀]
      simp [report]

end DSA.RAM.Marks
