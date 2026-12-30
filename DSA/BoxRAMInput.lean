/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMLines

@[expose] public section

/-!
# Input records and costs for the recovery sweep

After the box height, the tape contains records of five words.
The records carry a new-band indicator, label, two endpoint ranks
and the assigned row. The next-record pointer also bounds the
number of components already opened.
-/
namespace DSA.RAM.Recover
open Block
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}
variable {a h : ℕ} {z : Job} {js : List Job} {I : Input}
abbrev Store := Frame 12
abbrev Cmd := Block 12
abbrev Reg := Fin 12
variable {s t : Store}
open Strips (width narrow two)

def fields (l r c : ℕ → ℕ) (z : Job) : List ℕ :=
  [z.1.toNat,z.2,l z.2,r z.2,c z.2]

def payload (l r c : ℕ → ℕ) (js : List Job) := js.flatMap (fields l r c)
def tape (l r c : ℕ → ℕ) (b : ℕ) (js : List Job) : Input :=
  ((b:ℤ)::(payload l r c js).map Int.ofNat).toArray

structure Small (l r c : ℕ → ℕ) (W : ℕ) (z : Job) : Prop where
  label : z.2 ≤ W
  start : l z.2 ≤ W
  stop : r z.2 ≤ W
  row : c z.2 ≤ W

structure Base (I : Input) (b a : ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  addr : s.reg 2 = a
  span : s.reg 3 = I.size
  size : s.reg 4 = b

structure Ready (I : Input) (b a h d : ℕ) (s : Store) : Prop extends Base I b a s where
  count : s.reg 5 = d
  endAt : s.reg 6 = h

structure Loaded (l r c : ℕ → ℕ) (z : Job) (s : Store) : Prop where
  new : s.reg 7 = z.1.toNat
  label : s.reg 8 = z.2
  start : s.reg 9 = l z.2
  stop : s.reg 10 = r z.2
  row : s.reg 11 = c z.2

def logs (W : ℕ) := ((3*width W).log2+1)^2
def clock (W : ℕ) := 128*width W*logs W

theorem logs_pos (W : ℕ) : 0 < logs W := Nat.pow_pos (Nat.succ_pos _)
theorem clock_le (W : ℕ) : 128*width W ≤ clock W := Nat.le_mul_of_pos_right _ (logs_pos _)

theorem payload_length (l r c : ℕ → ℕ) (js : List Job) :
    (payload l r c js).length = 5*js.length := by
  induction js with
  | nil => rfl
  | cons z js ih =>
    rw [show payload l r c (z::js) = fields l r c z ++ payload l r c js from rfl,
      List.length_append,ih,List.length_cons,show (fields l r c z).length = 5 from rfl]
    omega

theorem tape_size (l r c : ℕ → ℕ) (b : ℕ) (js : List Job) :
    (tape l r c b js).size = 1+5*js.length := by
  simp [tape,payload_length,add_comm]

theorem mod_price (h : i ≤ W) (hb : b ≤ W) (hp : 0 < b) :
    price .mod i b ≤ 3*width W*logs W := by
  have he : evaluateInt .mod i b = (i%b:ℕ) := by simp [evaluateInt]
  have ha := narrow h
  have hd := narrow hb
  have hf := narrow ((Nat.mod_lt i hp).le.trans hb)
  let m := bits i + bits b + bits (i%b:ℕ)
  have hh : m ≤ 3*width W := by unfold m;omega
  have h₀ : m ≠ 0 := by unfold m bits;omega
  have hg : m.log2 ≤ (3*width W).log2 :=
    Nat.le_of_lt_succ ((Nat.log2_lt h₀).mpr (hh.trans_lt Nat.lt_log2_self))
  rw [price,he]
  exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (Nat.succ_le_succ hg) _)

def get (r : Reg) : Cmd := .atom (.inputWord r 2) ▷ .atom (.intBinary .add 2 2 1)
def got (s : Store) (a i : ℕ) (r : Reg) := (s.put r i).put 2 (a+1:ℕ)

theorem get_spec (r : Reg) (hr : 5 ≤ r.val) (h : Base I b a s)
    (hi : a < I.size) (he : I[a] = (i:ℤ)) (ha : I.size ≤ W) (hw : i ≤ W) :
    Exec I (get r) s (got s a i r) (8*width W) ∧ Base I b (a+1) (got s a i r) := by
  have hu (j : Reg) (hj : j.val < 5) : (s.put r i).reg j = s.reg j :=
    Function.update_of_ne (show j ≠ r by rintro rfl;omega) _ _
  have hf := Exec.read I s r 2 a h.addr hi
  rw [he] at hf
  have hg := Exec.binary I (s.put r i) .add 2 2 1 (by simp)
  rw [hu 2 (by decide),hu 1 (by decide),h.addr,h.one,
    show evaluateInt .add a 1 = (a+1:ℕ) by simp [evaluateInt]] at hg
  refine ⟨(hf.seq hg).weaken ?_,?_⟩
  · have := narrow (hi.le.trans ha)
    have := narrow hw
    have := Strips.inc_price ((Nat.succ_le_of_lt hi).trans ha)
    have := two W
    omega
  · have hh (j : Reg) (hj : j.val < 5) (hne : j ≠ 2) : (got s a i r).reg j = s.reg j :=
      (Function.update_of_ne hne _ _).trans (hu j hj)
    exact ⟨(hh 0 (by decide) (by decide)).trans h.zero,(hh 1 (by decide) (by decide)).trans h.one,
      by simp [got,Frame.put],(hh 3 (by decide) (by decide)).trans h.span,
      (hh 4 (by decide) (by decide)).trans h.size⟩

end DSA.RAM.Recover
