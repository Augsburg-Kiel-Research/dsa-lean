/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTransfer

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {F G : ℕ → ℕ} {P Q : ℕ → Prop} {A D H : E}

theorem remains_small {cmd : Cmd} (h : Runs B I cmd m n k)
    (hi : Exact.Valid B I) (hm : Small B m) : Small B n := by
  obtain ⟨_,_,_,_,hs⟩ := h hi hm { mem := fun i => m i } (fun _ => rfl)
  exact hs

def duplicate (a b d : ℕ) :=
  transfer (reg b) (addr d (reg 51)) (.get (addr a (reg 51)))

theorem duplicate_spec (I : Words) (hm : Small B m) (hk : m b = k)
    (ha : a < 32) (hd : d < 32) (he : a ≠ d) (hb : b < 128) (hb' : b ≠ 51)
    (fh : Fit (reg b) := by decide) (ft : Fit (addr d (reg 51)) := by decide)
    (fv : Fit (.get (addr a (reg 51))) := by decide) :
    ∃ n, Runs B I (duplicate a b d) m n (3*k+2) ∧
      Transferred m (loc d) (fun j => m (loc a j)) k n := by
  have hn := hk.symm.trans_le (hm b)
  refine transfer_spec B I _ _ (loc_unique _) (by intro i;unfold loc;omega) hn
    (fun _ _ => hm _) ?_ ?_ fh ft fv
  · intro u hu
    exact register ((hu b (moved.reg _ _ hb hb')).trans hk)
  · intro u hu i _ hi
    have hc := register (B := B) (I := I) hi
    exact ⟨at_loc hc _,(at_loc hc _).get (hu _ (moved.col hd ha he _ _))⟩

def Vector (m : Mem) (d k s : ℕ) (p : ℕ → ℚ) :=
  ∀ i < k, Code s (p i) (m (loc d i))

theorem Vector.copy {p : ℕ → ℚ} (h : Vector m a k s p)
    (ht : Transferred m (loc d) (fun j => m (loc a j)) k n) : Vector n d k s p := by
  intro i hi
  rw [ht.exact i hi]
  exact h i hi

theorem Vector.set {p : ℕ → ℚ} (h : Vector m d k s p) (hi : i < 128) (x : ℕ) :
    Vector (write m i x) d k s p := by
  intro j hj
  rw [write_ne (by unfold loc;omega : loc d j ≠ i)]
  exact h j hj

theorem Vector.add {p : ℕ → ℚ} (h : Vector m d k s p) (hi : i < k)
    (hz : Code s z x) :
    Vector (write m (loc d i) (m (loc d i)+x)) d k s (Function.update p i (p i+z)) := by
  intro j hj
  by_cases e : j = i
  · subst j
    rw [write_eq,Function.update_self]
    exact (h i hi).add hz
  · rw [write_ne ((loc_unique d).ne e),Function.update_of_ne e]
    exact h j hj

end DSA.RAM.Grouping
