/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMBusy

@[expose] public section

/-!
# Blocking inherited rows before coloring

Each blocked row number gives one store. Repetitions are harmless.
The remaining cells retain their previous value, initially zero.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

def tape (l r : ℕ → ℕ) (W : ℕ) (ys xs : List ℕ) : Input :=
  (((2+ys.length:ℕ) :: W :: (ys ++ Marks.pairs l r xs.reverse)).map Int.ofNat).toArray

theorem tape_size (l r : ℕ → ℕ) (W : ℕ) (ys xs : List ℕ) :
    (tape l r W ys xs).size = 2+ys.length+2*xs.length := by
  simp [tape,Marks.pairs_length]
  omega

theorem stream_old (l r : ℕ → ℕ) (W : ℕ) (ys xs : List ℕ) :
    Strips.Stream (tape l r W ys xs) 2 ys := by
  simpa [tape] using Strips.stream_aux [((2+ys.length:ℕ):ℤ),W]
    ((Marks.pairs l r xs.reverse).map Int.ofNat) ys

theorem stream_new (l r : ℕ → ℕ) (W : ℕ) (ys xs : List ℕ) :
    Strips.Stream (tape l r W ys xs) (2+ys.length) (Marks.pairs l r xs.reverse) := by
  simpa [tape,add_comm 2,add_assoc] using Strips.stream_aux
    (((2+ys.length:ℕ):ℤ)::(W:ℤ)::ys.map Int.ofNat) [] (Marks.pairs l r xs.reverse)

def pool : Cmd := get 5 ▷ .atom (.storeInt 5 7)
def more : Test 12 := ⟨.less,2,4⟩
def reserve : Cmd := .loop more pool

theorem reserve_spec (h : Base I n a s) (h₇ : s.reg 7 = W)
    (ht : Strips.Stream I a ys) (hs : a + ys.length = n)
    (hn : n ≤ I.size) (hw : I.size ≤ W) (hy : ∀ i ∈ ys, i ≤ W) :
    ∃ t, Exec I reserve s t ((ys.length+1)*(20*width W)) ∧ Base I n n t ∧
      t.out = s.out ∧ ∀ i, t.mem i = if i ∈ ys then (W:ℤ) else s.mem i := by
  induction ys generalizing a s with
  | nil =>
    have hz : a = n := by simpa using hs
    subst a
    have hg : more.eval s = false := by simp [Test.eval,more,compareInt,h.addr,h.size]
    refine ⟨s,(Exec.done hg).weaken ?_,h,rfl,by simp⟩
    simp only [Test.cost,more,h.addr,h.size,List.length_nil,zero_add,one_mul]
    have := narrow (hn.trans hw)
    have := two W
    omega
  | cons i ys ih =>
    rw [List.length_cons] at hs
    obtain ⟨⟨ha,he⟩,ht⟩ := ht
    let x := got s a i 5
    have hi := hy i List.mem_cons_self
    obtain ⟨h₁,hx⟩ := get_spec 5 (by decide) h ha he hw hi
    have hv : x.reg 7 = W := by simp [x,got,Frame.put,Function.update,h₇]
    have h₂ := Exec.store I x 5 7 i (by simp [x,got,Frame.put,Function.update])
    rw [hv] at h₂
    have hh : Base I n (a+1) (x.write i W) :=
      ⟨hx.zero,hx.one,hx.addr,hx.span,hx.size⟩
    obtain ⟨t,h₃,hb,ho,hm⟩ := ih hh hv ht (by omega)
      (fun j hj => hy j (List.mem_cons_of_mem _ hj))
    obtain ⟨hg,hc⟩ := counter_test (by omega : a ≤ n) h.addr h.size
    refine ⟨t,(Exec.more (hg.mpr (by omega)) (h₁.seq h₂) h₃).weaken ?_,hb,ho,?_⟩
    · rw [List.length_cons,Nat.succ_mul (ys.length+1)]
      have := narrow hi
      have := narrow (hn.trans hw)
      have := narrow (le_refl W)
      have := two W
      omega
    · intro j
      rw [hm]
      by_cases hj : j = i
      · simp [hj,Frame.write]
      · simp [hj,Frame.write,x,got,Frame.put]

theorem start_spec (hi : 0 < I.size) (he : I[0] = (n:ℤ)) (ha : I.size ≤ W) (hb : n ≤ W) :
    ∃ t, Exec I Recover.start {} t (16*width W) ∧ Base I n 1 t ∧ t.out = [] ∧ ∀ j, t.mem j = 0 := by
  let z : Store := {}
  let x := z.put 1 1
  let y := x.put 2 1
  let u := y.put 3 I.size
  have hh := Exec.read I u 4 0 0 (by simp [u,y,x,z,Frame.put,Function.update]) hi
  rw [he] at hh
  refine ⟨_,((Exec.const I z 1 1).seq ((Exec.const I x 2 1).seq
    ((Exec.length I y 3).seq hh))).weaken ?_,?_,rfl,fun _ => rfl⟩
  · have := narrow ha
    have := narrow hb
    have := two W
    rw [show bits (0:ℕ) = 1 from rfl,show bits 1 = 2 from rfl]
    omega
  · constructor <;> simp [u,y,x,z,Frame.put,Function.update]

def setup : Cmd := Recover.start ▷ get 7 ▷ reserve
def initial (W m : ℕ) := 24*width W + (m+1)*(20*width W)

theorem setup_spec (l r : ℕ → ℕ) (xs : List ℕ)
    (hw : 2+ys.length+2*xs.length ≤ W) (hy : ∀ i ∈ ys, i ≤ W) :
    let I := tape l r W ys xs
    ∃ t, Exec I setup {} t (initial W ys.length) ∧ Base I (2+ys.length) (2+ys.length) t ∧
      t.out = [] ∧ ∀ i, t.mem i = if i ∈ ys then (W:ℤ) else 0 := by
  let I := tape l r W ys xs
  have he : I.size = 2+ys.length+2*xs.length := tape_size _ _ _ _ _
  have ha := he.le.trans hw
  obtain ⟨s,h₁,hs,ho,hmem⟩ := start_spec (I:=I) (n:=2+ys.length) (by omega) rfl ha (by omega)
  obtain ⟨h₂,hu⟩ := get_spec 7 (by decide) hs (by omega) rfl ha (le_refl W)
  have hv : (got s 1 W 7).reg 7 = W := by simp [got,Frame.put,Function.update]
  obtain ⟨t,h₃,ht,ht',hm⟩ := reserve_spec hu hv (stream_old l r W ys xs) rfl (by omega) ha hy
  refine ⟨t,(h₁.seq (h₂.seq h₃)).weaken ?_,ht,ht'.trans ho,?_⟩
  · unfold initial
    omega
  · intro j
    rw [hm]
    simp [got,Frame.put,hmem]

end DSA.RAM.Rows
