/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMRows

@[expose] public section

namespace DSA.RAM.Exact

namespace Rows
variable {n : ℕ} {R : Rows} {X : Instance (Fin n)} {h : Fin n → ℕ}
    {r p q C j : ℕ} {y : Fin n → ℕ} {i : Fin n}

def Encodes (R : Rows) (y : Fin n → ℕ) (r q : ℕ) :=
  ∀ i j, R.At i r j → digit R.K q j = y i

theorem encode (R : Rows) (r : ℕ) (hc : C < radix R.K) (hy : ∀ i, y i ≤ C) :
    ∃ q < states R.K, cap R.K q = C ∧ R.Encodes y r q := by
  let f (k : ℕ) := if k = R.K then C else
    if u : R.id r k - 1 < n then y ⟨_,u⟩ else 0
  have hf (k : ℕ) : f k < radix R.K := by
    unfold f
    split
    · exact hc
    split
    · exact (hy _).trans_lt hc
    exact rad_pos _
  refine ⟨word R.K f (R.K+1),word_lt (fun k _ => hf k),?_,?_⟩
  · rw [cap,top (fun k _ => hf k)]
    simp [f]
  intro i j hj
  rw [word_digit (fun k _ => hf k) (hj.1.trans (Nat.lt_succ_self _))]
  simp [f,hj.1.ne,hj.2,i.isLt]

theorem Layout.link (H : R.Layout X h) (hr : r < R.N)
    (hy : Sweep.Valid X.Meet h C (List.finRange n) y)
    (hp : R.Encodes y r p) (hq : R.Encodes y (r+1) q)
    (hc : cap R.K p ≤ C) (he : cap R.K q = C) : R.Step r p q := by
  refine ⟨hc.trans_eq he.symm,?_⟩
  intro j hj k hk hn
  obtain ⟨i,hi⟩ := H.lookup _ hr j hj hn
  rw [hq _ _ hi,H.size _ hr _ _ hi,he]
  refine ⟨hy.1 i (by simp),fun hki => hp i k ⟨hk,hki.trans hi.2⟩,?_⟩
  intro hm hd
  obtain ⟨l,hl⟩ := H.lookup _ hr k hk hm
  have hil : i ≠ l := by
    rintro rfl
    exact hd (H.unique _ hr _ _ _ hi hl)
  have hmeet := (H.meetings i l).mpr ⟨_,hr,⟨j,hi⟩,⟨k,hl⟩⟩
  rw [hq _ _ hl,H.size _ hr _ _ hl]
  exact hy.2 i (by simp) l (by simp) hil hmeet

theorem Layout.path (H : R.Layout X h) (hr : r ≤ R.N)
    (hy : Sweep.Valid X.Meet h C (List.finRange n) y) (hc : C ≤ R.K^2) :
    ∃ q, R.Reach r q ∧ cap R.K q ≤ C ∧ R.Encodes y r q := by
  induction r with
  | zero =>
    refine ⟨0,.start,by simp [cap],?_⟩
    exact fun i j hj => (hj.ne (H.empty j hj.1)).elim
  | succ r ih =>
    obtain ⟨p,hp,hpc,hpe⟩ := ih (by omega)
    have hu (i : Fin n) : y i ≤ C :=
      (Nat.le_add_right _ _).trans (hy.1 i (by simp))
    obtain ⟨q,hq,hqc,hqe⟩ := encode R (r+1) (hc.trans_lt (width_ok R.K)) hu
    exact ⟨q,.next hp hq (H.link hr hy hpe hqe hpc hqc),hqc.le,hqe⟩

theorem Layout.complete (H : R.Layout X h) :
    ∃ q, R.Reach R.N q ∧ ∀ T, X.Feasible T → (cap R.K q:ℝ) ≤ T := by
  obtain ⟨C,y,_,ho⟩ := H.integral.search (List.nodup_finRange _) (by simp)
  have hc : C ≤ R.K^2 := by
    exact_mod_cast ho.2 _ (X.feasible_square H.integral.unit H.bounded)
  have hy := H.integral.floor ho.1 (List.finRange n)
  simp only [Nat.floor_natCast] at hy
  obtain ⟨q,hq,hc',_⟩ := H.path le_rfl hy hc
  exact ⟨q,hq,fun T hT => (Nat.cast_le.mpr hc').trans (ho.2 T hT)⟩

end Rows

end DSA.RAM.Exact
