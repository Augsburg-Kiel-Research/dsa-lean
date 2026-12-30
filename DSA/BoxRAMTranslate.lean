/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCastMemory

@[expose] public section

/-!
# Translating input, output and sparse accesses

The compiler uses register 22 for addresses. The result states of
the source programs may use all twelve registers without restriction.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def density (B : ℕ) := 128*span B

def mass (ls : List ℕ) := (ls.map fun i : ℕ => bits i).sum

def Sim (B : ℕ) (J : Input) (m : Mem) (c : Cmd) (s u : Source) (n : ℕ) :=
  ∀ t ls, Holds m s ls t → next m s + n ≤ m 12 → ls.length+n ≤ B →
    ∃ w ks, Exec J c t w (density B*n) ∧ Holds m u ks w ∧ w.out = t.out ∧
      next m u ≤ next m s + n ∧ ks.length ≤ ls.length+n ∧ mass ks ≤ mass ls + n

theorem density_pos (B : ℕ) : 1 ≤ density B :=
  Nat.mul_pos (by decide) (span_pos B)

theorem scale (B n : ℕ) : n ≤ density B*n :=
  Nat.le_mul_of_pos_left _ (density_pos _)

theorem flex {w c : ℕ} (h : c ≤ 100*span B + 20*w) :
    c ≤ density B*(w+1) := by
  have hh : w ≤ span B*w := Nat.le_mul_of_pos_left _ (span_pos _)
  rw [density,mul_add,mul_one,mul_assoc]
  omega

theorem Sim.weaken {c : Cmd} (h : Sim B J m c s u n) (hn : n ≤ k) : Sim B J m c s u k := by
  intro t ls hs hn' hk
  obtain ⟨w,ks,hw,hv,ho,h₁,h₂,h₃⟩ := h t ls hs (by omega) (by omega)
  exact ⟨w,ks,hw.weaken (Nat.mul_le_mul_left _ hn),hv,ho,by omega,by omega,by omega⟩

theorem Sim.unchanged {c : Cmd} (h : ∀ t ls, Holds m s ls t →
    ∃ w, Exec J c t w n ∧ Holds m u ls w ∧ w.out = t.out) (ho : u.out = s.out) :
    Sim B J m c s u n := by
  intro t ls hs _ _
  obtain ⟨w,hw,hv,hout⟩ := h t ls hs
  exact ⟨w,ls,hw.weaken (scale B _),hv,hout,by unfold next;rw [ho];omega,by omega,by omega⟩

def addr (p : SrcReg) : Cmd :=
  .atom (.intBinary .add 22 12 (dst p)) ▷ .atom (.intBinary .add 22 22 (dst p))
def get (r p : SrcReg) : Cmd := addr p ▷ .atom (.loadInt (dst r) 22)
def read (r p : SrcReg) : Cmd :=
  .atom (.intBinary .add 22 14 (dst p)) ▷ .atom (.loadInt (dst r) 22)
def emit (r : SrcReg) : Cmd :=
  .atom (.storeInt 15 (dst r)) ▷ .atom (.intBinary .add 15 15 20)
def store (p r : SrcReg) : Cmd :=
  addr p ▷ .atom (.storeInt 22 (dst r)) ▷ .atom (.storeInt 18 22) ▷
    .atom (.intBinary .add 18 18 21)

theorem add (J : Input) (r : DstReg) {l g : DstReg} (hl : t.reg l = a) (hg : t.reg g = b) :
    Exec J (.atom (.intBinary .add r l g)) t (t.put r (a+b:ℕ))
      (bits a+bits b+bits (a+b:ℕ)+1) := by
  have hh := Exec.binary J t .add r l g (by simp)
  rw [hl,hg,price,show evaluateInt .add a b = (a+b:ℕ) by simp [evaluateInt]] at hh
  exact hh

theorem addr_spec (hl : Layout B I m) (h : Holds m s ls t) (hp : s.reg p = j) (J : Input) :
    ∃ w, Exec J (addr p) t w (8*span B+10*bits j) ∧ Holds m s ls w ∧
      w.reg 22 = cell m j ∧ w.out = t.out := by
  have h₁ := add J 22 h.start ((h.reg _).trans hp)
  have h' := h.scratch (m 12+j:ℕ)
  have h₂ := add J 22
    (show (t.put 22 (m 12+j:ℕ)).reg 22 = (m 12+j:ℕ) by simp [Frame.put])
    ((h'.reg _).trans hp)
  refine ⟨_,(h₁.seq h₂).weaken ?_,h'.scratch _,by simp [Frame.put,cell],rfl⟩
  have := short hl.top
  have := Exact.sum (m 12) j
  have := Exact.sum (m 12+j) j
  have := span_pos B
  omega

theorem sim_read (hl : Layout B I m) (hp : s.reg p = j) (hi : j < I.size) (r : SrcReg) :
    Sim B J m (read r p) s (s.put r I[j]) (bits j+2*bits I[j]+1) := by
  intro t ls h hn _
  have h₁ := add J 22 h.input ((h.reg _).trans hp)
  have h' := h.scratch (m 14+j:ℕ)
  have h₂ := Exec.load J (t.put 22 (m 14+j:ℕ)) (dst r) 22 (m 14+j) (by simp [Frame.put])
  rw [h'.read hl (by omega) hi] at h₂
  refine ⟨_,ls,(h₁.seq h₂).weaken (flex ?_),h'.put _ _,rfl,?_,by omega,by omega⟩
  · have := hl.range
    have := hl.top
    unfold next at hn
    have := short (B:=B) (by omega : m 14+j ≤ B)
    have := short (B:=B) (by omega : m 14 ≤ B)
    have := span_pos B
    omega
  · exact Nat.le_add_right _ _

theorem sim_get (hl : Layout B I m) (hp : s.reg p = j) (r : SrcReg) :
    Sim B J m (get r p) s (s.put r (s.mem j)) (bits j+2*bits (s.mem j)+1) := by
  intro t ls h _ _
  obtain ⟨u,h₁,hu,hj,ho⟩ := addr_spec hl h hp J
  have h₂ := Exec.load J u (dst r) 22 _ hj
  rw [hu.temp] at h₂
  refine ⟨_,ls,(h₁.seq h₂).weaken (flex ?_),hu.put _ _,ho,Nat.le_add_right _ _,by omega,by omega⟩
  have := cell_short hl j
  have := span_pos B
  omega

theorem sim_emit (hl : Layout B I m) (r : SrcReg) :
    Sim B J m (emit r) s (s.send (s.reg r)) (2*bits (s.reg r)+1) := by
  intro t ls h hn _
  have h₁ := Exec.store J t 15 (dst r) _ h.output
  rw [h.reg] at h₁
  have h₂ := add J (t:=t.write (next m s) (s.reg r)) 15 (l:=15) (g:=20)
    (a:=next m s) (b:=1) h.output h.one
  refine ⟨_,ls,(h₁.seq h₂).weaken (flex ?_),h.send (by omega) _,rfl,?_,by omega,by omega⟩
  · have := hl.top
    have := short (B:=B) (by omega : next m s ≤ B)
    have := short (B:=B) (by omega : next m s+1 ≤ B)
    have := span_pos B
    rw [show bits (1:ℕ) = 2 from rfl]
    omega
  · simp only [next,Frame.send,List.length_cons]
    omega

theorem sim_store (hl : Layout B I m) (hp : s.reg p = j) (r : SrcReg) :
    Sim B J m (store p r) s (s.write j (s.reg r)) (bits j+2*bits (s.reg r)+1) := by
  intro t ls h _ hk
  obtain ⟨u,h₁,hu,hj,ho⟩ := addr_spec hl h hp J
  let v := u.write (cell m j) (s.reg r)
  have h₂ := Exec.store J u 22 (dst r) _ hj
  rw [hu.reg] at h₂
  have h₃ := Exec.store J v 18 22 (slot m ls.length) hu.cursor
  rw [show v.reg 22 = cell m j from hj] at h₃
  have h₄ := add J (t:=v.write (slot m ls.length) (cell m j)) 18 (l:=18) (g:=21)
    (a:=slot m ls.length) (b:=2) hu.cursor hu.two
  have he : slot m ls.length + 2 = slot m (j::ls).length := by simp [slot];omega
  rw [he] at h₄
  refine ⟨_,j::ls,(h₁.seq (h₂.seq (h₃.seq h₄))).weaken (flex ?_),hu.record _ _,ho,
    Nat.le_add_right _ _,by rw [List.length_cons];omega,?_⟩
  · have := cell_short hl j
    have := slot_short hl (by omega : ls.length ≤ B)
    have := slot_short hl (by rw [List.length_cons];omega : (j::ls).length ≤ B)
    have := span_pos B
    rw [show bits (2:ℕ) = 3 from rfl]
    omega
  · simp only [mass,List.map_cons,List.sum_cons]
    omega

end DSA.RAM.Embed
