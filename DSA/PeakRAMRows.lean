/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMScale

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Exact.Term
open scoped DSA.RAM.Block

variable {B n D P j : ℕ} {e : Events n} {h : Fin n → ℕ}
    {m t : Mem} {i : Fin n}

def vector (D P : ℕ) (h : Fin n → ℕ) : Fin (n+n+1) → ℕ :=
  Fin.cases P (Fin.append h (fun i => code D P (h i)))

theorem vector_eq (D P : ℕ) (h : Fin n → ℕ) :
    output (vector D P h) =
      (P:ℤ) :: (List.ofFn (fun i => (h i:ℤ)) ++ List.ofFn (fun i => (code D P (h i):ℤ))) := by
  rw [output,List.ofFn_succ,List.ofFn_add]
  simp [vector]
  funext i
  rw [← Fin.natAdd_eq_addNat,Fin.append_right]

structure ReadyRows (D P : ℕ) (h : Fin n → ℕ) (m : Mem) (j : ℕ) : Prop where
  peak : m 0 = P
  length : m 2 = n+n+1
  first : m (bottom 1) = P
  fields : ∀ i : Fin n, i.val < j →
    m (bottom (i.val+2)) = h i ∧ m (bottom (n+i.val+2)) = code D P (h i)

theorem ReadyRows.holds (c : ReadyRows D P h m n) : Holds (vector D P h) m := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact c.first
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [vector,Fin.cases_succ,Fin.append_left]
    exact (c.fields k k.isLt).1
  rw [vector,Fin.cases_succ,Fin.append_right]
  exact (c.fields k k.isLt).2

theorem ReadyRows.stable (c : ReadyRows D P h m j) (g : Keep 8 m t) :
    ReadyRows D P h t j := by
  refine ⟨(g.before _ (by decide)).trans c.peak,(g.before _ (by decide)).trans c.length,
    (g.after _ (by decide)).trans c.first,?_⟩
  intro i hi
  rw [g.after _ (by unfold bottom;omega),g.after _ (by unfold bottom;omega)]
  exact c.fields _ hi

theorem ReadyRows.bump (c : ReadyRows D P h m j) (k : ℕ) :
    ReadyRows D P h (write m 7 k) j := by
  refine ⟨by simp [write,c.peak],by simp [write,c.length],?_,?_⟩
  · rw [write_ne (by unfold bottom;omega),c.first]
  intro i hi
  rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega)]
  exact c.fields _ hi

def storeResult (D P : ℕ) (h : Fin n → ℕ) (i : Fin n) (m : Mem) :=
  write (write m (bottom (i.val+2)) (h i)) (bottom (n+i.val+2)) (code D P (h i))

theorem ReadyRows.extend (c : ReadyRows D P h m i.val) :
    ReadyRows D P h (storeResult D P h i m) (i.val+1) := by
  unfold storeResult
  refine ⟨?_,?_,?_,?_⟩
  · rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega),c.peak]
  · rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega),c.length]
  · rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega),c.first]
  intro l hl
  by_cases he : l = i
  · subst l
    rw [write_ne (by unfold bottom;omega),write_eq,write_eq]
    exact ⟨rfl,rfl⟩
  have hi : l.val < i.val := by omega
  rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega),
    write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega)]
  exact c.fields _ hi

def putBoth := set (adr (reg 7 + E.lit 2)) height ▷
  set (adr (nJobs + reg 7 + E.lit 2)) (reg 11)
def convert := screen ▷ putBoth

theorem put_both (u : Limits D B h) (he : m 7 = i.val) (hr : m 11 = code D P (h i)) :
    Runs B (source e h D) putBoth m (storeResult D P h i m) 2 := by
  have hp := height_term (B := B) (e := e) (h := h) (a := header D) he i.isLt
  have hx := ((register he).add (lit 2)).bottom_term.save hp (u.room.heights i)
  let t := write m (bottom (i.val+2)) (h i)
  have ht : t 7 = i.val := by unfold t; rw [write_ne (by unfold bottom;omega),he]
  have hv : t 11 = code D P (h i) := by unfold t;rw [write_ne (by unfold bottom;omega),hr]
  have hn := n_jobs (B := B) (e := e) (h := h) (a := header D) (m := t)
  have hy := ((hn.add (register ht)).add (lit 2)).bottom_term.save (register hv) (code_le u _ _)
  have hh := hx.seq hy
  exact hh

def beginRows := set (.lit 2) (nEvents + E.lit 1) ▷ set (adr (.lit 1)) (reg 0)
def convertRows := beginRows ▷ scan 7 nJobs convert
def convertCost (D n : ℕ) := 2+(1+(n*(screenCost D+2+1+1)+1))

theorem convert_rows (u : Limits D B h) (hp : 0 < P) (hu : P ≤ B) (hm : m 0 = P) :
    ∃ t, Runs B (source e h D) convertRows m t (convertCost D n) ∧
      t 2 = n+n+1 ∧ Holds (vector D P h) t := by
  have hl := n_events (B := B) (e := e) (h := h) (a := header D) (m := m)
  have hc := (hl.add (lit 1)).assign 2 u.jobs
  let v := write m 2 (2*n+1)
  have hv : v 0 = P := by simp [v,write,hm]
  have hf := ((lit (B := B) (I := source e h D) 1).bottom_term).save (register hv) hu
  let w := write v (bottom 1) P
  let A (j : ℕ) (t : Mem) := t 7 = j ∧ ReadyRows D P h t j
  have hw : ReadyRows D P h w 0 := by
    refine ⟨?_,?_,write_eq ..,fun _ h => by omega⟩
    · simp [w,bottom,write,hv]
    simp [w,v,bottom,write,two_mul]
  have hi : A 0 (write w 7 0) := ⟨write_eq ..,hw.bump 0⟩
  have hb (j : ℕ) (_ : j ≤ n) (t : Mem) (ht : A j t) :
      t 7 = j ∧ Term B (source e h D) t nJobs n := ⟨ht.1,n_jobs⟩
  have hg (j : ℕ) (hj : j < n) (t : Mem) (ht : A j t) :
      ∃ s, Runs B (source e h D) convert t s (screenCost D+2) ∧ s 7 = j ∧
        A (j+1) (write s 7 (j+1)) := by
    let l : Fin n := ⟨j,hj⟩
    have ht' : Job P l t := ⟨ht.2.peak,ht.1⟩
    obtain ⟨s,hs,hk,he⟩ := screen_run (e := e) u hp ht'
    have hz := (ht'.stable hk).index
    have hr := put_both (e := e) u hz he
    have gx := hs.seq hr
    refine ⟨_,gx,?_,write_eq ..,((ht.2.stable hk).extend (i := l)).bump _⟩
    unfold storeResult
    rw [write_ne (by unfold bottom;omega),write_ne (by unfold bottom;omega),hz]
  have hn : n ≤ B := by have := u.jobs;omega
  obtain ⟨t,ht,_,ha⟩ := scanning A hb hn hg hi
  have hg' := (hc.seq hf).seq ht
  exact ⟨_,hg',ha.length,ha.holds⟩

end DSA.RAM.Peak
