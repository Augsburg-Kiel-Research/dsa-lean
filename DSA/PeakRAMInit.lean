/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitList
public import DSA.GroupNominal
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block
set_option maxRecDepth 8192

open Machine.SweepTape

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem} {hd : 0 < d}
    {h : Space n d B}

theorem Preserved.post (p : Preserved n m t) (a : Initial X d B m) (r : ∀ i, Row X d i t)
    (u : Column t 16 43 (subtag (Restore.selected X d)) (ordered (Restore.selected X d)))
    (hd : 0 < d) (h : Space n d B) : Post X hd h t := by
  have zero (i : ℕ) (hi : i < 128) (hi' : i < 40 ∨ 43 < i) (hj : clear i) : t i = 0 :=
    (p.reg i hi hi').trans (a.zero i hj)
  refine ⟨p.input a r hd h,⟨?_,?_,?_,u,?_,?_,?_⟩,p.persistent a.header r,
    zero 54 (by decide) (by decide) (by unfold clear;decide),
    zero 55 (by decide) (by decide) (by unfold clear;decide),
    zero 56 (by decide) (by decide) (by unfold clear;decide),
    (p.reg 57 (by decide) (by decide)).trans a.positions.pointer,
    (p.reg 58 (by decide) (by decide)).trans a.positions.free,?_⟩
  · rw [zero 30 (by decide) (by decide) (by unfold clear;decide)]
    exact Code.zero _
  · rw [p.reg 31 (by decide) (by decide),a.positions.high]
    change Code (unit n) ((↑(2*n:ℕ):ℚ)+1) (horizon n)
    simp [Code,horizon]
  · exact zero 1 (by decide) (by decide) (by unfold clear;decide)
  · exact ⟨zero 34 (by decide) (by decide) (by unfold clear;decide),by simp [ArrayOf,rootCall,root]⟩
  · intro i _
    rw [p.mass i,a.zero _ (by unfold clear loc;omega)]
    exact Code.zero _
  · simp [rootCall,root]
  intro j hj
  have hs := h.stack
  unfold afterTmp basePtr Grouping.slots loc at hs
  rw [p.tail j (by omega),a.zero _ (by unfold clear;omega)]

def program := initCode ▷ loadRows ▷ selectTiny
def cost (n d : ℕ) := initCost d + (loadCost n + selectCost n 1)

theorem run (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) (hb : B = bound n d) :
    ∃ t, Runs B (data X d) program Order.blank t (cost n d) ∧ Post X hd h t ∧ t 65 = B := by
  obtain ⟨u,hu,ha⟩ := init_run X hd h hb
  obtain ⟨v,hv,hf,hr⟩ := load_run hd h ha
  have hn := (hf 10 (unaffected (by decide) (by decide))).trans ha.header.count
  obtain ⟨t,ht,he,hc⟩ := select_run hd h hn hr
  have hp := preserve hf he
  exact ⟨_,hu.seq (hv.seq ht),hp.post ha (fun i => (hr i).after he) hc hd h,
    (hp.header ha.header).boundary⟩

omit [Nonempty (Fin n)] in
theorem cost_le (n : ℕ) (hd : 0 < d) :
    cost n d ≤ 3000*(n+(32768*d)^5+1) := by
  have hh := Parameters.classes_le (Restore.large hd)
  have he : Restore.degree d = 32768*d := precision_eq _
  have := Nat.le_self_pow (by decide : 5 ≠ 0) (Restore.degree d)
  unfold cost initCost genCost roundCost levels Order.startCost Order.countsCost Order.multCost loadCost
    Grouping.selectCost
  rw [← he]
  omega

theorem Post.root (p : Post X hd h m) (hm : Small B m) :
    Frames.RootInput (config X hd h) (ordered (Restore.selected X d)) (2*n) m := p.start hm

theorem setup (X : Instance (Fin n)) (hd : 0 < d) :
    let B := bound n d
    let C := config X hd (enough n hd)
    ∃ t, Runs B (data X d) program Order.blank t (cost n d) ∧
      Frames.RootInput C (ordered (Restore.selected X d)) (2*n) t ∧
      Nominal.Persistent X d (unit n) t ∧ t 65 = B := by
  obtain ⟨t,ht,pt,hb⟩ := run X hd (enough n hd) rfl
  obtain ⟨_,_,_,_,hm⟩ := ht ((enough n hd).valid X hd) (fun _ => Nat.zero_le _) {} (fun _ => rfl)
  exact ⟨_,ht,pt.root hm,pt.persistent,hb⟩

end DSA.RAM.Peak.Init
