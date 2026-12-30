/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDuplicate

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ}

def appendAt (d b a r : ℕ) :=
  transfer (reg r) (addr d (reg b+reg 51)) (.get (addr a (reg 51)))

def offset (d k i : ℕ) := loc d (k+i)

theorem offset.unique (d k : ℕ) : Function.Injective (offset d k) := by
  intro i j h
  unfold offset loc at h
  omega

theorem appendAt_spec (I : Words) (hm : Small B m) (hk : m b = k) (hl : m r = l)
    (ha : a < 32) (hd : d < 32) (he : a ≠ d) (hb : b < 128) (hb' : b ≠ 51)
    (hr : r < 128) (hr' : r ≠ 51)
    (fh : Fit (reg r) := by decide) (ft : Fit (addr d (reg b + reg 51)) := by decide)
    (fv : Fit (.get (addr a (reg 51))) := by decide) :
    ∃ n, Runs B I (appendAt d b a r) m n (3*l+2) ∧
      Transferred m (offset d k) (fun j => m (loc a j)) l n := by
  have hn := hl.symm.trans_le (hm r)
  refine transfer_spec B I _ _ (offset.unique ..) (by intro i;unfold offset loc;omega) hn
    (fun _ _ => hm _) ?_ ?_ fh ft fv
  · intro u hu
    exact register ((hu r (by rintro (h|⟨j,_,h⟩) <;> first | omega | unfold offset loc at h;omega)).trans hl)
  · intro u hu i _ hi
    have hc := register (B := B) (I := I) hi
    have hw : u b = k := by
      rw [hu b (by rintro (h|⟨j,_,h⟩) <;> first | omega | unfold offset loc at h;omega),hk]
    refine ⟨at_loc ((register hw).add hc) _,(at_loc hc _).get (hu _ ?_)⟩
    rintro (h|⟨j,hj,h⟩) <;> simp only [offset,loc] at * <;> omega

theorem Transferred.append {t : Mem}
    (h : Transferred m (offset d xs.length) (fun j => m (loc a j)) ys.length t)
    (hu : ArrayOf m d tag xs) (hv : ArrayOf m a tag ys) :
    ArrayOf t d tag (xs++ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases he : i < xs.length
  · rw [List.getElem_append_left he,h.area _ ?_]
    · exact hu i he
    · rintro (h|⟨j,_,h⟩) <;> simp only [offset,loc] at h <;> omega
  · rw [List.getElem_append_right (by omega)]
    have hh := h.exact (i-xs.length) (by omega)
    rw [offset,Nat.add_sub_of_le (by omega : xs.length ≤ i)] at hh
    exact hh.trans (hv _ (by omega))

def catChanges := duplicate 15 34 19 ▷ appendAt 19 34 5 5 ▷ set (.lit 46) (reg 34+reg 5)
def CatArea (k j : ℕ) := j = 46 ∨ moved (loc 19) k j

theorem catChanges_spec (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (hl : Column m 15 34 tag xs) (hr : Column m 5 5 tag ys) (hb : xs.length+ys.length ≤ B) :
    ∃ n, Runs B I catChanges m n (3*(xs.length+ys.length)+5) ∧
      Area (CatArea (xs.length+ys.length)) m n ∧ Column n 19 46 tag (xs++ys) := by
  obtain ⟨u,hu,ha⟩ := duplicate_spec (d := 19) I hm hl.len (by decide : 15 < 32) (by decide)
    (by decide) (by decide) (by decide)
  have he := (ha.area 34 (moved.reg _ _ (by decide) (by decide))).trans hl.len
  have he' := (ha.area 5 (moved.reg _ _ (by decide) (by decide))).trans hr.len
  obtain ⟨v,hv',hw⟩ := appendAt_spec (d := 19) I (remains_small hu hv hm) he he'
    (by decide : 5 < 32) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl' : ArrayOf u 19 tag xs := fun j hj => (ha.exact j hj).trans (hl.arr j hj)
  have hr' := hr.arr.keep ha.area (fun _ _ => moved.col (by decide) (by decide) (by decide) _ _)
  have hy := hw.append hl' hr'
  have hg : Area (moved (loc 19) (xs.length+ys.length)) m v := by
    refine Area.trans (n := u) (ha.area.mono ?_) (hw.area.mono ?_)
    · rintro j (h|⟨i,hi,h⟩)
      · exact .inl h
      · exact .inr ⟨i,by omega,h⟩
    · rintro j (h|⟨i,hi,h⟩)
      · exact .inl h
      · exact .inr ⟨xs.length+i,by omega,h⟩
  have h1 := (hg 34 (moved.reg _ _ (by decide) (by decide))).trans hl.len
  have h2 := (hg 5 (moved.reg _ _ (by decide) (by decide))).trans hr.len
  have ht := ((register (B := B) (I := I) h1).add (register h2)).assign 46 hb
  have hs := hu.seq (hv'.seq ht)
  refine ⟨_,hs.weaken (by omega),(hg.mono (Q := CatArea _) (fun _ h => .inr h)).set _
    (.inl rfl),?_,hy.set (by decide) _⟩
  rw [write_eq,List.length_append]

end DSA.RAM.Grouping
