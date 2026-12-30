/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAddLoad

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}

def saturate := branch .less (reg 0) (atRow (reg 51))
  (set (addr 0 (reg 51)) (reg 0)) .skip

def clip := scan 51 (reg 1) saturate ▷ set (addr 0 (reg 1)) (.lit 0)

def clipped (m : Mem) (i : ℕ) := write m (loc 0 i) (min (m 0) (m (loc 0 i)))

theorem saturate_spec (I : Words) (he : m 51 = i) (hb : m 0 ≤ B) :
    Runs B I saturate m (clipped m i) 2 := by
  have ht := register (B := B) (I := I) (rfl : m 0 = m 0)
  have ha := at_loc (register (B := B) (I := I) he) 0
  have hc := ht.lt (ha.get rfl)
  unfold clipped
  by_cases hh : m 0 < m (loc 0 i)
  · rw [min_eq_left hh.le]
    have hr := hc.use (d := .skip) hh (ha.save ht hb)
    exact hr
  · rw [min_eq_right (not_lt.mp hh),show write m (loc 0 i) (m (loc 0 i)) = m from
      Function.update_eq_self ..]
    have hr := hc.miss (c := set (addr 0 (reg 51)) (reg 0)) hh
      ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact hr

theorem clip_spec (I : Words) (he : m 1 = k) (hb : m 0 ≤ B) (hk : k ≤ B) :
    ∃ n, Runs B I clip m n (4*k+3) ∧ Area (moved (loc 0) (k+1)) m n ∧
      (∀ j < k, n (loc 0 j) = min (m 0) (m (loc 0 j))) ∧ n (loc 0 k) = 0 := by
  let R (i : ℕ) (u : Mem) := u 51 = i ∧ Area (moved (loc 0) i) m u ∧
    ∀ j < i, u (loc 0 j) = min (m 0) (m (loc 0 j))
  have init : R 0 (write m 51 0) := ⟨write_eq ..,(Area.refl _ m).set _ (.inl rfl),by simp⟩
  have bound (j : ℕ) (_ : j ≤ k) (v : Mem) (hv : R j v) :
      v 51 = j ∧ Term B I v (reg 1) k :=
    ⟨hv.1,register ((hv.2.1 _ (moved.reg _ _ (by decide) (by decide))).trans he)⟩
  have mono {u : Mem} {i : ℕ} (h : Area (moved (loc 0) i) m u) :
      Area (moved (loc 0) (i+1)) m u := by
    apply h.mono
    rintro j (h|⟨l,hl,e⟩)
    · exact .inl h
    · exact .inr ⟨l,by omega,e⟩
  have step (i : ℕ) (_ : i < k) (u : Mem) (hr : R i u) :
      ∃ v, Runs B I saturate u v 2 ∧ v 51 = i ∧ R (i+1) (write v 51 (i+1)) := by
    have hc := hr.2.1 0 (moved.reg _ _ (by decide) (by decide))
    have hu := saturate_spec I hr.1 (hc.trans_le hb)
    refine ⟨_,hu,(write_ne (by unfold loc;omega : 51 ≠ loc 0 i) ..).trans hr.1,
      write_eq ..,((mono hr.2.1).set _ (.inr ⟨i,by omega,rfl⟩)).set _ (.inl rfl),?_⟩
    intro j hj
    rw [write_ne (by unfold loc;omega : loc 0 j ≠ 51),clipped]
    by_cases h : j = i
    · subst j
      rw [write_eq,hc,hr.2.1 _ (moved.past 0 i i le_rfl)]
    rw [write_ne ((loc_unique 0).ne h)]
    exact hr.2.2 _ (by omega)
  obtain ⟨v,hv,_,hw,hr⟩ := scanning R bound hk step init
  have hl := (hw 1 (moved.reg _ _ (by decide) (by decide))).trans he
  have ht := (at_loc (register (B := B) (I := I) hl) 0).save (lit 0) (Nat.zero_le B)
  have hs := hv.seq ht
  refine ⟨_,hs.weaken (by omega),(mono hw).set _ (.inr ⟨k,by omega,rfl⟩),?_,write_eq ..⟩
  intro j hj
  rw [write_ne ((loc_unique 0).ne hj.ne)]
  exact hr _ hj

end DSA.RAM.Grouping
