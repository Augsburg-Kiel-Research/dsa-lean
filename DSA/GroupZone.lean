/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupSibling
public import DSA.GroupCohortRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ} {f mass : ℕ → ℚ}

def slots (N R : ℕ) := N+R+2
def basePtr (N R : ℕ) := loc 0 (slots N R)
def afterTmp (N R : ℕ) := basePtr N R + 3*N

/-- All scans use the same interleaved record array. A disjoint
range following it contains the three scratch arrays for radix sort. -/
def Zone (N R : ℕ) (P Q : ℕ → Prop) (j : ℕ) :=
  (j < 128 ∧ P j) ∨ (∃ d < 32, Q d ∧ stripe d (slots N R) j) ∨
    (basePtr N R ≤ j ∧ j < afterTmp N R)

def Preserves (N R : ℕ) (P Q : ℕ → Prop) (m n : Mem) := Area (Zone N R P Q) m n

theorem Preserves.reg (h : Preserves N R P Q m n) (i : ℕ) (hi : i < 128) (hp : ¬P i) :
    n i = m i := by
  apply h
  rintro (⟨_,e⟩|⟨d,_,_,e⟩|⟨e,_⟩)
  · exact hp e
  · exact stripe.reg hi d _ e
  · unfold basePtr loc at e
    omega

theorem Preserves.col (h : Preserves N R P Q m n) (d : ℕ) (hd : d < 32) (hp : ¬Q d)
    (hi : i < slots N R) : n (loc d i) = m (loc d i) := by
  apply h
  rintro (⟨e,_⟩|⟨a,ha,he,j,hj,h'⟩|⟨e,_⟩)
  · unfold loc at e;omega
  · have : a = d := by unfold loc at h';omega
    exact hp (this ▸ he)
  · unfold basePtr loc at e
    omega

theorem Preserves.after (h : Preserves N R P Q m n) (hi : afterTmp N R ≤ i) :
    n i = m i := by
  apply h
  unfold afterTmp basePtr loc at hi
  rintro (⟨e,_⟩|⟨a,ha,he,j,hj,h'⟩|⟨_,e⟩)
  · omega
  · unfold loc at h';omega
  · unfold afterTmp basePtr loc at e;omega

theorem Preserves.mono (h : Preserves N R P Q m n) (hp : ∀ i, P i → P' i)
    (hq : ∀ i, Q i → Q' i) : Preserves N R P' Q' m n := by
  refine Area.mono h ?_
  rintro i (⟨e,f⟩|⟨a,ha,hb,hc⟩|e)
  · exact .inl ⟨e,hp _ f⟩
  · exact .inr (.inl ⟨_,ha,hq _ hb,hc⟩)
  · exact .inr (.inr e)

theorem Preserves.join (h : Preserves N R P Q m n) (g : Preserves N R P' Q' n v) :
    Preserves N R (fun i => P i ∨ P' i) (fun d => Q d ∨ Q' d) m v :=
  Area.trans (h.mono (fun _ x => .inl x) (fun _ x => .inl x))
    (g.mono (fun _ x => .inr x) (fun _ x => .inr x))

theorem basePtr_lower (N R : ℕ) : loc 0 N ≤ basePtr N R := by
  unfold basePtr slots loc
  omega

theorem small_slot (hi : i < N) (R : ℕ) : i < slots N R := by
  unfold slots
  omega

theorem row_slot (hi : i ≤ R+1) (N : ℕ) : i < slots N R := by
  unfold slots
  omega

theorem Zone.stripe (hq : Q d) (hd : d < 32) (hi : k ≤ slots N R) (h : stripe d k i) :
    Zone N R P Q i := by
  obtain ⟨j,hj,hj'⟩ := h
  exact .inr (.inl ⟨d,hd,hq,j,hj.trans_le hi,hj'⟩)

theorem Zone.pass (h : Pass d r k i) (hd : d < 32) (hq : Q d) (hr : r < 128)
    (hp : P r) (ha : P 41) (hb : P 42) (hk : k ≤ slots N R) : Zone N R P Q i := by
  rcases h with rfl|rfl|rfl|h
  · exact .inl ⟨by decide,ha⟩
  · exact .inl ⟨by decide,hb⟩
  · exact .inl ⟨hr,hp⟩
  · exact Zone.stripe hq hd hk h

end DSA.RAM.Grouping
