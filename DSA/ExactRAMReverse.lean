/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMAddresses

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r q : ℕ} {R : Rows} {m t : Mem} {I : Words}
    {T : ℕ → ℕ → ℕ} {qs : ℕ → ℕ} {y : Fin n → ℕ}
    {X : Instance (Fin n)} {h : Fin n → ℕ}

def predecessor := set (.lit 8) (E.get (index (reg 7) (reg 8)) - E.lit 1)
def retreat := set (.lit 7) (reg 7 - E.lit 1)
def previous := copyRow ▷ predecessor ▷ retreat
def descend := set (.lit 7) (reg 1) ▷ loop (.lit 0) (reg 7) previous
def descendCost (R : Rows) := 1+(R.N*(copyCost R.K+(1+1)+1)+1)

theorem Replay.previous (u : Replay R T qs y) (e : Enough B R n)
    (hr : r ≤ R.N) (hp : 0 < r) (s : Stage R n r (qs r) T m)
    (hk : Known R y r 0 m) :
    ∃ t, Runs B I Exact.previous m t (copyCost R.K+(1+1)) ∧
      Stage R n (r-1) (qs (r-1)) T t ∧ Known R y (r-1) 0 t := by
  obtain ⟨v,hv,ha,hk'⟩ := copy_row (I := I) e s hr (u.decode r hr) hk
  have hh := u.links _ hr
  have he := (ha.stored r hr _ hh.1.lt).trans (hh.2 hp).1
  have hi := ((register (B := B) (I := I) ha.row).index_term
    (register ha.state) ha.env.toConfig).get he
  have hh' := (u.links (r-1) (by omega)).1.lt.le.trans e.room
  have hc := ((hi.sub (lit 1) (by omega)).eq (Nat.add_sub_cancel _ _)).assign 8 hh'
  have hu := Keep.write (l := 8) v 8 (qs (r-1))
  have hs := (hu.before 7 (by decide)).trans ha.row
  have ht := ((register (B := B) (I := I) hs).sub (lit 1) hp).assign 7
    ((Nat.sub_le _ _).trans (hr.trans e.rows))
  have hg := Keep.write (l := 7) (write v 8 (qs (r-1))) 7 (r-1)
  have hw := (hu.mono (k := 7)).trans hg
  refine ⟨_,hv.seq (hc.seq ht),⟨ha.env.stable hw,ha.stored.stable hw,
    write_eq ..,?_⟩,(hk'.drop hp).stable hw⟩
  simp [write]

theorem Replay.down (u : Replay R T qs y) (e : Enough B R n)
    (c : Env R n m) (hs : Stored R T m) (h0 : m 8 = qs R.N) :
    ∃ t, Runs B I descend m t (descendCost R) ∧ Env R n t ∧ Known R y 0 0 t := by
  let A (i : ℕ) (t : Mem) := Stage R n (R.N-i) (qs (R.N-i)) T t ∧ Known R y (R.N-i) 0 t
  have hw := Keep.write (l := 7) m 7 R.N
  have hi : A 0 (write m 7 R.N) := by
    refine ⟨⟨c.stable hw,hs.stable hw,write_eq ..,by simp [write,h0]⟩,?_⟩
    rintro i (⟨s,a,b,_⟩ | ⟨j,a,_⟩) <;> omega
  have hb (i : ℕ) (_ : i ≤ R.N) (t : Mem) (ht : A i t) :
      E.safe B I t (.lit 0) ∧ E.safe B I t (reg 7) ∧
        (E.val I t (.lit 0) < E.val I t (reg 7) ↔ i < R.N) := by
    refine ⟨trivial,trivial,?_⟩
    change 0 < t 7 ↔ _
    rw [ht.1.row]
    omega
  have hg (i : ℕ) (h : i < R.N) (t : Mem) (ht : A i t) :
      ∃ v, Runs B I Exact.previous t v (copyCost R.K+(1+1)) ∧ A (i+1) v := by
    obtain ⟨v,hv,ha,hk⟩ := u.previous (I := I) e (Nat.sub_le _ i) (by omega) ht.1 ht.2
    rw [Nat.sub_sub] at ha hk
    exact ⟨_,hv,ha,hk⟩
  obtain ⟨v,hv,ha,hk⟩ := Runs.iterate _ _ A hb hg hi
  rw [Nat.sub_self] at hk
  have hz := (register (B := B) (I := I) c.rows).assign 7 e.rows
  exact ⟨_,hz.seq hv,ha.env,hk⟩

def solve := forward ▷ minimum ▷ descend
def solveCost (R : Rows) := forwardCost R + (minCost R.K + descendCost R)

def Holds (y : Fin n → ℕ) (m : Mem) := ∀ i, m (bottom (i.val+1)) = y i

theorem solve_spec (H : R.Layout X h) (e : Enough B R n) (c : Env R n m) (hz : Blank R m) :
    ∃ t, Runs B I solve m t (solveCost R) ∧ Env R n t ∧
      ∃ (y : Fin n → ℕ) (C : ℕ), Holds y t ∧ X.Optimal (fun i => (y i:ℝ)) C ∧
        ∀ i, y i ≤ B := by
  obtain ⟨v,hv,ha,hf⟩ := forward_run (I := I) e c hz
  obtain ⟨w,hw,hb,hg,hq,hmin⟩ := minimum_run (I := I) e ha hf H
  let T (r q : ℕ) := w (cell R r q)
  have ht : R.Table T := hg
  obtain ⟨qs,y,he,hl,hy,ho⟩ := ht.solution H hq hmin
  have hu : Replay R T qs y := ⟨hl,hy⟩
  obtain ⟨t,hr,hd,hk⟩ := hu.down (I := I) e hb (fun _ _ _ _ => rfl) he.symm
  refine ⟨_,hv.seq (hw.seq hr),hd,y,_,?_,ho,?_⟩
  · intro i
    obtain ⟨r,hrr,hi⟩ := H.cover i
    exact hk i (.inl ⟨r,hrr,H.pos hi,hi⟩)
  intro i
  obtain ⟨r,hrr,j,hj⟩ := H.cover i
  rw [← hy _ hrr _ _ hj]
  exact (Nat.mod_lt _ (rad_pos R.K)).le.trans e.base

end DSA.RAM.Exact
