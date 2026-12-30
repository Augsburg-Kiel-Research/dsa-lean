/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTranslate

@[expose] public section

/-!
# Instruction simulation
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def liftOp : Instruction 12 → Cmd
  | .intConst r x => .atom (.intConst (dst r) x)
  | .intMove r p => .atom (.intMove (dst r) (dst p))
  | .intBinary op r p q => .atom (.intBinary op (dst r) (dst p) (dst q))
  | .bitLength r p => .atom (.bitLength (dst r) (dst p))
  | .inputSize r => .atom (.intMove (dst r) 13)
  | .inputWord r p => read r p
  | .storeInt p r => store p r
  | .loadInt r p => get r p
  | .emit r => emit r
  | _ => .skip

theorem sim_binary (op : IntOperation) (r p q : SrcReg)
    (h : (op = .div ∨ op = .mod) → s.reg q ≠ 0) :
    Sim B J m (.atom (.intBinary op (dst r) (dst p) (dst q))) s
      (s.put r (evaluateInt op (s.reg p) (s.reg q))) (price op (s.reg p) (s.reg q)+1) := by
  refine Sim.unchanged ?_ rfl
  intro t ls hs
  have he := Exec.binary J t op (dst r) (dst p) (dst q) (by rw [hs.reg];exact h)
  rw [hs.reg,hs.reg] at he
  exact ⟨_,he,hs.put _ _,rfl⟩

theorem sim_op (hl : Layout B I m) (op : Instruction 12) (hp : primitive op = true)
    (h : (effect I s op).status = .running) :
    Sim B J m (liftOp op) s (readFrame (effect I s op)) (instructionCost I s.state op) := by
  cases op with
  | jump | branchInt | halt => contradiction
  | intConst r x =>
    refine Sim.unchanged ?_ rfl
    intro t ls hs
    exact ⟨_,Exec.const J t _ _,hs.put _ _,rfl⟩
  | intMove r p =>
    refine Sim.unchanged ?_ rfl
    intro t ls hs
    have he := Exec.move J t (dst r) (dst p)
    rw [hs.reg] at he
    exact ⟨_,he,hs.put _ _,rfl⟩
  | intBinary op r p q =>
    have hh : ¬((op = .div ∨ op = .mod) ∧ s.reg q = 0) := by
      intro hh
      simp [effect,execute,Frame.state,hh,fail] at h
    have he : readFrame (effect I s (.intBinary op r p q)) =
        s.put r (evaluateInt op (s.reg p) (s.reg q)) := by
      simp [effect,execute,Frame.state,hh,readFrame,setInt,Frame.put]
      rfl
    rw [he]
    exact sim_binary _ _ _ _ (fun h₁ h₂ => hh ⟨h₁,h₂⟩)
  | bitLength r p =>
    refine Sim.unchanged ?_ rfl
    intro t ls hs
    have he := Exec.size J t (dst r) (dst p)
    rw [hs.reg] at he
    exact ⟨_,he,hs.put _ _,rfl⟩
  | inputSize r =>
    intro t ls hs _ _
    have he := Exec.move J t (dst r) 13
    rw [hs.size,hl.size] at he
    refine ⟨_,ls,he.weaken ?_,hs.put _ _,rfl,Nat.le_add_right _ _,by omega,by omega⟩
    change 2*bits I.size+1 ≤ density B*(bits I.size+1)
    exact flex (by have := span_pos B;omega)
  | inputWord r p =>
    have hh : 0 ≤ s.reg p ∧ (s.reg p).toNat < I.size := by
      by_contra hn
      simp [effect,execute,Frame.state,hn,fail] at h
    let j := (s.reg p).toNat
    have hj : s.reg p = j := (Int.toNat_of_nonneg hh.1).symm
    have hi : j < I.size := hh.2
    have he : readFrame (effect I s (.inputWord r p)) = s.put r I[j] := by
      simp [effect,execute,Frame.state,hj,hi,readFrame,setInt,Frame.put]
      rfl
    rw [he]
    simp only [instructionCost,payload,Frame.state,hj,Int.toNat_natCast,
      Array.getElem?_eq_getElem hi,Option.getD_some]
    exact sim_read hl hj hi _
  | loadInt r p =>
    have hh : 0 ≤ s.reg p := by
      by_contra hn
      simp [effect,execute,Frame.state,hn,addressOf,fail] at h
    let j := (s.reg p).toNat
    have hj : s.reg p = j := (Int.toNat_of_nonneg hh).symm
    have he : readFrame (effect I s (.loadInt r p)) = s.put r (s.mem j) := by
      simp [effect,execute,Frame.state,hj,readFrame,setInt,Frame.put,addressOf]
      rfl
    rw [he]
    simp only [instructionCost,payload,Frame.state,hj,Int.toNat_natCast]
    exact sim_get hl hj _
  | storeInt p r =>
    have hh : 0 ≤ s.reg p := by
      by_contra hn
      simp [effect,execute,Frame.state,hn,addressOf,fail] at h
    let j := (s.reg p).toNat
    have hj : s.reg p = j := (Int.toNat_of_nonneg hh).symm
    have he : readFrame (effect I s (.storeInt p r)) = s.write j (s.reg r) := by
      simp [effect,execute,Frame.state,hj,readFrame,Frame.write,addressOf]
      rfl
    rw [he]
    simp only [instructionCost,payload,Frame.state,hj]
    exact sim_store hl hj _
  | emit r => exact sim_emit hl _

end DSA.RAM.Embed
