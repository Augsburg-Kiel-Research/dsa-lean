/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMExpr

@[expose] public section

namespace DSA.RAM.Exact

open Block
open scoped DSA.RAM.Block

abbrev Store := Frame 32
abbrev Cmd := Block 32
def scratch (d : ℕ) : Fin 32 := ⟨d % 32, Nat.mod_lt _ (by decide)⟩
def Has (s : Store) (m : Mem) := ∀ j, s.mem j = m j

structure Same (d : ℕ) (s t : Store) : Prop where
  mem : t.mem = s.mem
  out : t.out = s.out
  earlier : ∀ i < d, t.reg (scratch i) = s.reg (scratch i)

variable {s t u : Store} {d B : ℕ} {I : Words} {m : Mem}

theorem Same.chain (h : Same d s t) {i : ℕ} (h' : Same i t u) (hi : d ≤ i := by omega) :
    Same d s u :=
  ⟨h'.mem.trans h.mem,h'.out.trans h.out,fun _j hj =>
    (h'.earlier _ (hj.trans_le hi)).trans (h.earlier _ hj)⟩

theorem Same.has (h : Same d s t) (hs : Has s m) : Has t m :=
  fun i => by rw [h.mem,hs]

theorem put (s : Store) (x : ℤ) (hd : d < 32) : Same d s (s.put (scratch d) x) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have hn : scratch i ≠ scratch d := by
    intro he
    have hh := congrArg Fin.val he
    simp [scratch,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt (hi.trans hd)] at hh
    omega
  simp [Frame.put,hn]

theorem charge {op : IntOperation} {x y : ℤ} {c : ℕ}
    (h : bits x + bits y + bits (evaluateInt op x y) ≤ c * span B) :
    price op x y + 1 ≤ ((c+1)^3+1)*unit B := by
  let v := bits x + bits y + bits (evaluateInt op x y)
  have hc : v+1 ≤ (c+1)*span B := by
    rw [add_mul,one_mul]
    have := span_pos B
    omega
  have hu : v.log2+1 ≤ (c+1)*span B := by
    have hv : 0 < v := by unfold v bits; omega
    have : v.log2 < v := (Nat.log2_lt hv.ne').mpr Nat.lt_two_pow_self
    omega
  rw [add_mul,one_mul]
  apply Nat.add_le_add _ (unit_pos B)
  rw [unit,← mul_pow,pow_succ _ 2,mul_comm]
  have hw : v ≤ (c+1)*span B := by omega
  have hh := Nat.mul_le_mul hw (Nat.pow_le_pow_left hu 2)
  have ht := Nat.le_mul_of_pos_right ((c+1)*span B)
    (Nat.pow_pos (by omega : 0 < (c+1)*span B) (n := 2))
  cases op <;> first | exact hh | exact hw.trans ht

theorem word_charge {x c : ℕ} (h : x ≤ c * span B) : x ≤ c * unit B :=
  h.trans (Nat.mul_le_mul_left _ (span_le B))

theorem inputWord (I : Words) (s : Store) (r : Fin 32) (a : ℕ)
    (ha : s.reg r = a) (hi : a < I.size) :
    Exec (encodeInput I) (.atom (.inputWord r r)) s (s.put r (load I a))
      (bits a+2*bits (load I a)+1) := by
  have h : a < (encodeInput I).size := by simpa [encodeInput]
  simpa [load,hi,encodeInput] using Exec.read (encodeInput I) s r r a ha h

namespace E

def depth : E → ℕ
  | .lit _ => 0
  | .size e | .read e | .get e => depth e
  | .bin _ a b => max (depth a) (depth b + 1)

def bill : E → ℕ
  | .lit c => 2 * bits c + 1
  | .get a | .read a => bill a + (weight a + 3)
  | .size a => bill a + (2*weight a + 1)
  | .bin op a b => bill a + bill b + ((weight a+weight b+weight (.bin op a b)+1)^3+1)

def build (d : ℕ) : E → Cmd
  | .lit c => .atom (.intConst (scratch d) c)
  | .get a => build d a ▷ .atom (.loadInt (scratch d) (scratch d))
  | .read a => build d a ▷ .atom (.inputWord (scratch d) (scratch d))
  | .size a => build d a ▷ .atom (.bitLength (scratch d) (scratch d))
  | .bin op a b => (build d a ▷ build (d+1) b) ▷
      .atom (.intBinary op (scratch d) (scratch d) (scratch (d+1)))

theorem compile (e : E) (hd : d + e.depth < 32)
    (hI : Valid B I) (hm : Small B m) (h : e.safe B I m) (hs : Has s m) :
    ∃ t, Exec (encodeInput I) (build d e) s t (e.bill * unit B) ∧
      Same d s t ∧ t.reg (scratch d) = e.val I m := by
  have hv := val_bound hI hm h
  induction e generalizing s d with
  | lit c =>
    exact ⟨_,(Exec.const _ s (scratch d) c).weaken (Nat.le_mul_of_pos_right _
      (unit_pos B)),put s _ (by omega),by simp [Frame.put,val]⟩
  | get a ih =>
    have ha := val_bound (e := a) hI hm h
    obtain ⟨t,ht,hu,hv'⟩ := ih hd h hs ha
    have hh := Exec.load (encodeInput I) t (scratch d) (scratch d) _ hv'
    rw [hu.has hs] at hh
    rw [bill,add_mul]
    refine ⟨_,ht.seq (hh.weaken ?_),hu.chain (put t _ (by omega)),by simp [Frame.put,val]⟩
    rw [weight,val,one_mul] at hv
    apply word_charge
    rw [add_mul]
    have := span_pos B
    omega
  | read a ih =>
    rw [safe] at h
    have ha := val_bound hI hm h.1
    obtain ⟨t,ht,hu,hv'⟩ := ih hd h.1 hs ha
    have hh := inputWord I t (scratch d) _ hv' h.2
    rw [bill,add_mul]
    refine ⟨_,ht.seq (hh.weaken ?_),hu.chain (put t _ (by omega)),by simp [Frame.put,val]⟩
    rw [weight,val,one_mul] at hv
    apply word_charge
    rw [add_mul]
    have := span_pos B
    omega
  | size a ih =>
    have ha := val_bound (e := a) hI hm h
    obtain ⟨t,ht,hu,hv'⟩ := ih hd h hs ha
    have hh := Exec.size (encodeInput I) t (scratch d) (scratch d)
    rw [hv',Int.natAbs_natCast] at hh
    rw [bill,add_mul]
    refine ⟨_,ht.seq (hh.weaken ?_),hu.chain (put t _ (by omega)),by simp [Frame.put,val]⟩
    rw [weight,val] at hv
    apply word_charge
    rw [add_mul,mul_assoc,one_mul]
    have := span_pos B
    omega
  | bin op a b ih ig =>
    rw [depth] at hd
    rw [safe] at h
    have ha := val_bound hI hm h.1
    have hb := val_bound hI hm h.2.1
    obtain ⟨t,ht,hu,ha'⟩ := ih (d := d) (by omega) h.1 hs ha
    obtain ⟨v,hv',hw,hb'⟩ := ig (d := d+1) (by omega) h.2.1 (hu.has hs) hb
    have hh := Exec.binary (encodeInput I) v op (scratch d) (scratch d) (scratch (d+1))
      (by rw [hb'];exact Arith.divisor h.2.2)
    rw [hw.earlier d (by omega),ha',hb',Arith.correct h.2.2] at hh
    rw [bill,add_mul,add_mul]
    refine ⟨_,(ht.seq hv').seq (hh.weaken ?_),(hu.chain hw).chain (put v _ (by omega)),
      by simp [Frame.put,val]⟩
    apply charge
    rw [add_mul,add_mul,Arith.correct h.2.2]
    exact Nat.add_le_add (Nat.add_le_add ha hb) hv

end E

end DSA.RAM.Exact
