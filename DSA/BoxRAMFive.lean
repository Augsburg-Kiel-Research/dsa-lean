/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMOutput

@[expose] public section

/-!
# Five array-to-array subroutines for unit boxing

Each command reads its contiguous input from an array and writes
the same words as its standalone counterpart into a second array.
The remaining caller cells are preserved, including the header.
All five commands can therefore be used inside Exact.Runs proofs.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}
variable {W i b' h d : ℕ} {l r' c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {js : List Recover.Job} {K : Words}

def find := invoke Marks.main
def route := invoke Dispatch.main
def select := invoke Strips.main
def color := invoke Rows.main
def recover := invoke Recover.main

theorem find_spec (K : Words) (hl : Layout B (Marks.tape l r' xs ys) m)
    (hu : m 15 + Marks.amount W xs.length ys.length ≤ m 12) (hB : W ≤ B)
    (hx : Marks.short l r' W xs) (hy : Marks.short l r' W ys)
    (hn : 0 < xs.length) (hi : 1+2*xs.length+2*ys.length ≤ W) :
    Runs B K find m (copy m ((Marks.starts l xs:ℤ)::Marks.report l r' xs ys))
      (Marks.amount W xs.length ys.length+1) := by
  obtain ⟨s,he,ho⟩ := Marks.raw_spec hx hy hn hi
  exact invoke_spec K hl hu he ho ((report_fits hx (by omega) _).mono hB)

theorem route_spec (K : Words) (hl : Layout B (Dispatch.tape l r' ms xs) m)
    (hu : m 15 + Dispatch.amount W xs.length ms.length ≤ m 12) (hB : W ≤ B)
    (hx : Recover.Ranked X l r') (hi : Marks.short l r' W xs)
    (hm : Dispatch.Ranked W ms) (ha : 1+ms.length+2*xs.length ≤ W) :
    Runs B K route m (copy m (Dispatch.report X ms xs))
      (Dispatch.amount W xs.length ms.length+1) := by
  obtain ⟨s,he,ho⟩ := Dispatch.raw_spec hx hi hm ha
  exact invoke_spec K hl hu he ho (dispatch_fits _ (by omega) _)

theorem select_spec {A D : Box.Fast.Stable ℕ} (K : Words) (hl : Layout B I m)
    (hu : m 15 + Strips.tick W * (5*n+2) ≤ m 12) (hB : W ≤ B)
    (hp : Strips.Packed I k n xs ys) (h : Strips.Valid W k n xs ys)
    (hk : 0 < k) (hv : Box.Fast.Paired A D Box.Fast.liveAll xs ys) :
    Runs B K select m (copy m (Strips.words (Strips.trace k n 0 Box.Fast.liveAll xs ys)))
      (Strips.tick W * (5*n+2)+1) := by
  obtain ⟨s,he,ho⟩ := Strips.raw_spec hp h
  refine invoke_spec K hl hu he ho (words_fits ?_)
  intro p hmem
  have hh : ys.filter Box.Fast.liveAll = ys := List.filter_eq_self.mpr fun _ _ => rfl
  have ht := Strips.trace_perm (k:=k) (n:=n) hv
    (by rw [hh,hp.equal];exact Nat.le_mul_of_pos_left _ hk) 0
  rw [hh] at ht
  have h₁ := h.right p.1 (ht.mem_iff.mp (List.mem_map.mpr ⟨_,hmem,rfl⟩))
  have h₂ := (Strips.trace_range _ _ _ _ _ _ _ hmem).2
  have := h.size
  exact ⟨h₁.trans hB,by omega⟩

theorem color_spec (K : Words) (hl : Layout B (Rows.tape l r' W ys xs) m)
    (hu : m 15 + Rows.amount W ys.length xs.length ≤ m 12) (hB : W ≤ B)
    (hx : Recover.Ranked X l r') (ho : Rows.sorted X xs) (hd : xs.Nodup)
    (ha : 2+ys.length+2*xs.length ≤ W) (hw : Rows.short l r' W xs) (hy : ∀ i ∈ ys, i ≤ W) :
    Runs B K color m (copy m (Rows.painted X ys.toFinset xs).reverse)
      (Rows.amount W ys.length xs.length+1) := by
  obtain ⟨s,he,hout⟩ := Rows.raw_spec hx ho hd ha hw hy
  have := List.toFinset_card_le ys
  exact invoke_spec K hl hu he hout (fits_reverse (paint_fits _ _ hd (by omega)))

theorem recover_spec (K : Words) (hl : Layout B (Recover.tape l r' c b js) m)
    (hu : m 15 + (16*Strips.width W + (js.length+1)*Recover.clock W) ≤ m 12) (hB : W ≤ B)
    (hp : 0 < b) (hb : b ≤ W) (hi : 1+5*js.length ≤ W)
    (hw : ∀ z ∈ js, Recover.Small l r' c W z) :
    Runs B K recover m (copy m (Recover.output l r' c b 0 0 js))
      (16*Strips.width W + (js.length+1)*Recover.clock W+1) := by
  obtain ⟨s,he,ho⟩ := Recover.raw_spec hp hb hi hw
  exact invoke_spec K hl hu he ho ((output_fits hp hb (by omega) hw 0).mono hB)

end DSA.RAM.Embed
