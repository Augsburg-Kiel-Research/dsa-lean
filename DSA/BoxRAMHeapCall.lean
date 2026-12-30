/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMFilter

@[expose] public section

/-!
# Passing a vector to an embedded subroutine

The callee takes an array of natural numbers. The high-level
interface uses a vector, with length held outside the data.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
open Exact.VectorSort (Arr)

def data (xs : List ℕ) : Input := (xs.map Int.ofNat).toArray
def words (xs : List ℕ) : List ℤ := xs.map Int.ofNat

def header (a : ℕ) (size : E) :=
  set (.lit 2) size ▷ set (.lit 13) (length a) ▷ set (.lit 14) (reg a + E.lit 1) ▷
    set (.lit 15) (reg 0 + E.lit 1)

def call (c : Cmd) (a d : ℕ) (size : E) := header a size ▷ c ▷ commit d

def callCost (n : ℕ) := 4+(n+3)

theorem header_spec (hs : Space B m n) (hx : Vector m a xs)
    (he : Term B I m e y) (hn : y+1 ≤ n) (hf : Fit e := by decide)
    (hl : Fit (length a) := by decide) (ha : Fit (reg a + E.lit 1) := by decide) :
    ∃ t, Runs B I (header a e) m t 4 ∧ Draft m t ∧ t 2 = y ∧
      t 13 = xs.length ∧ t 14 = m a+1 ∧ t 15 = m 0+1 := by
  let v := write m 2 y
  let w := write v 13 xs.length
  let p := write w 14 (m a+1)
  have h₀ := hs.room
  have h₁ := hx.view.hi
  have hv : Draft m v := (Draft.refl _).temp hs _ (by decide)
  have hw : Draft m w := hv.temp hs _ (by decide)
  have hp : Draft m p := hw.temp hs _ (by decide)
  have q₁ := he.assign 2 (by omega) hf
  have q₂ := (hv.toReadOnly.vector hx).length (I:=I) (B:=B)
  have q₃ := ((register (I:=I) (B:=B) (hw.vars _ hx.slot)).add (lit 1)).assign 14 (by omega) ha
  have q₄ := ((register (I:=I) (B:=B) hp.pos).add (lit 1)).assign 15 (by omega)
  have hall := q₁.seq ((q₂.assign 13 (by omega) hl).seq (q₃.seq q₄))
  refine ⟨_,hall,hp.temp hs _ (by decide),?_,?_,?_,write_eq ..⟩ <;>
    simp [p,w,v,write,Function.update]

theorem layout (hs : Space B m n) (hx : Vector m a xs) (ht : Draft m t)
    (h₁ : t 13 = xs.length) (h₂ : t 14 = m a+1) (h₃ : t 15 = m 0+1) :
    Embed.Layout B (data xs) t := by
  have hb := ht.boundary.trans hs.boundary
  have := hs.start
  have := hs.room
  have := hx.view.hi
  refine ⟨by simpa [data] using h₁,by omega,hb.le,?_,?_,?_⟩
  · simp [data,h₂,h₃]
    omega
  · intro i hi
    have hh : i < xs.length := by simpa [data] using hi
    have ha := hx.view.lo
    rw [h₂,ht.same _ (by omega) (by omega),hx.view.data _ hh]
    simp [data]
  · intro i hi
    rw [ht.free _ (by rw [← ht.boundary];exact hi),hs.free _ (by omega)]

theorem call_spec (hx : Vector m a xs) (he : Term B I m e ys.length)
    (hk : ys.length ≤ n)
    (hc : ∀ t, Embed.Layout B (data xs) t → t 15+n ≤ t 12 →
      Runs B I c t (Embed.copy t (words ys)) n)
    (hd : Slot d := by decide) (hf : Fit e := by decide)
    (hl : Fit (length a) := by decide) (ha : Fit (reg a + E.lit 1) := by decide) :
    Produces B I (call c a d e) m (callCost n) (dest d) (fun u => Vector u d ys) := by
  intro hs
  have hn : ys.length+1 ≤ callCost n := by unfold callCost;omega
  obtain ⟨t,ht,hu,h₂,h₁₃,h₁₄,h₁₅⟩ := header_spec hs hx he hn hf hl ha
  have hb := hu.boundary.trans hs.boundary
  have hh := hs.room
  have hm := hs.start
  have htop : t 15+n ≤ t 12 := by unfold callCost at hh;omega
  have hrun := hc t (layout hs hx hu h₁₃ h₁₄ h₁₅) htop
  let w := Embed.copy t (words ys)
  have hlen : (words ys).length = ys.length := List.length_map _
  have hw : Draft m w := by
    apply hu.keep
    intro i hi
    apply Embed.copy_else
    unfold Slot at hi
    rw [hlen]
    have := hs.boundary
    omega
  have hw' : w 2 = ys.length := (Embed.copy_else (Or.inl (by omega : 2 < t 15))).trans h₂
  have ho : Arr w (m 0+1) ys := by
    intro i hi
    rw [← h₁₅]
    have he := Embed.copy_at (xs:=words ys) t i (by omega)
    simp only [words,List.getElem_map] at he
    exact he
  obtain ⟨u,hf,hg,hx⟩ := seal_spec (I:=I) hs hw hd hw' hn ho
  have hall := ht.seq (hrun.seq hf)
  exact ⟨u,hall,hg,hx⟩

end DSA.RAM.UnitHeap
