/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDescend

@[expose] public section

/-!
# Materializing the mark-priority vector for job dispatch
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}
variable {ms : List ℚ}

def start := zero 3 ▷ set (.lit 4) (reg 2) ▷ set (.lit 5) (reg 1)
def search := start ▷ descend
def writeMark := search ▷ put (entry 153 target)
def priorities := set (.lit 2) (length 153) ▷ scan 1 (reg 2) writeMark ▷ commit 143
def priorityCost (k : ℕ) := tabCost k (3+(5*k+1)+1)

theorem start_spec (hi : t 1 = i) (hk : t 2 = k) (hb : k ≤ B) (hil : i < k) (I : Words) :
    ∃ u, Runs B I start t u 3 ∧ Range u 0 k i ∧ Quiet t u := by
  let v := write t 3 0
  let w := write v 4 k
  have hv : v 2 = k := (write_ne (by decide) _ _).trans hk
  have hw : w 1 = i := (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans hi)
  have he := ((lit (I:=I) (m:=t) 0).assign 3 (Nat.zero_le B)).seq
    (((register (I:=I) hv).assign 4 hb).seq ((register (I:=I) hw).assign 5 (hil.le.trans hb)))
  refine ⟨_,he,⟨?_,?_,write_eq ..⟩,?_⟩
  · exact (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans (write_eq ..))
  · exact (write_ne (by decide) _ _).trans (write_eq ..)
  · exact fun _ hj => (write_ne (by omega) _ _).trans
      ((write_ne (by omega) _ _).trans (write_ne (by omega) _ _))

theorem search_spec (hi : t 1 = i) (hk : t 2 = k) (hb : k ≤ B)
    (hil : i < k) (hd : k < 2^d) (I : Words) :
    ∃ u, Runs B I search t u (3+(5*k+1)) ∧ Quiet t u ∧ Term B I u target (position d k i) := by
  obtain ⟨v,hv,hr,hq⟩ := start_spec hi hk hb hil I
  obtain ⟨u,hu,hq',hu'⟩ := descend_spec hr hil (by simpa using hb) hd I
  exact ⟨_,hv.seq hu,hq.trans hq',hu'.eq (zero_add _)⟩

theorem priority_step {out : List ℕ}
    (hs : Space B m n) (hv : Vector m 153 (ms.map Dispatch.mark))
    (ht : TabState m out i t) (he : out = (Dispatch.priority d ms).map Dispatch.mark)
    (hi : i < ms.length) (hd : ms.length < 2^d)
    (hm : ∀ z ∈ ms, Dispatch.mark z ≤ B) (hn : ms.length+1 ≤ n) (I : Words) :
    ∃ u, Runs B I writeMark t u (3+(5*ms.length+1)+1) ∧ u 1 = i ∧
      TabState m out (i+1) (write u 1 (i+1)) := by
  have hlen : out.length = ms.length := by
    rw [he,List.length_map,(Dispatch.priority_perm hd).length_eq]
  have h₀ := hs.start
  have hh := hs.room
  obtain ⟨v,h₁,hq,hp⟩ := search_spec ht.cursor (ht.size.trans hlen)
    (by omega : ms.length ≤ B) hi hd I
  have hv' : Draft m v := by
    apply ht.draft.keep
    intro j hj
    have := hs.boundary
    unfold Slot at hj
    exact hq _ (by omega)
  have hi' : i < out.length := hi.trans_eq hlen.symm
  have hf := (hv'.toReadOnly.vector hv).entry hp (by rw [List.length_map];exact position_lt _ hi)
  have heq : (ms.map Dispatch.mark)[position d ms.length i]'(by
      rw [List.length_map];exact position_lt _ hi) = out[i] := by
    subst out
    rw [List.getElem_map,List.getElem_map,position_hit hd hi]
  have hsmall : out[i] ≤ B := by rw [← heq,List.getElem_map];exact hm _ (List.getElem_mem _)
  have ht' : v 1 = i := (hq 1 (by decide)).trans ht.cursor
  have h₂ := fill (hf.eq heq) hsmall
  unfold Fills at h₂
  rw [hv'.pos,ht'] at h₂
  have h₃ := hv'.write out[i] (i:=m 0+1+i)
    (by rw [hs.boundary];omega) (.inr (by omega))
  have hall := h₁.seq h₂
  refine ⟨_,hall,(write_ne (by omega) _ _).trans ht',⟨h₃.temp hs _ (by decide),write_eq ..,
    (write_ne (by decide) _ _).trans ((write_ne (by omega) _ _).trans
      ((hq 2 (by decide)).trans ht.size)),?_⟩⟩
  intro j hj hj'
  rw [write_ne (by omega)]
  by_cases he : j = i
  · subst j
    exact write_eq ..
  · rw [write_ne (by omega),hq _ (by omega),ht.data _ (by omega) hj']

theorem priorities_spec (hv : Vector m 153 (ms.map Dispatch.mark)) (hd : ms.length < 2^d)
    (hm : ∀ z ∈ ms, Dispatch.mark z ≤ B) (I : Words) :
    Produces B I priorities m (priorityCost ms.length) (dest 143)
      (fun t => Vector t 143 ((Dispatch.priority d ms).map Dispatch.mark)) := by
  intro hs
  let out := (Dispatch.priority d ms).map Dispatch.mark
  have hlen : out.length = ms.length := by simp [out,(Dispatch.priority_perm hd).length_eq]
  have hn : ms.length+1 ≤ priorityCost ms.length := by
    have := Nat.le_mul_of_pos_right ms.length
      (by omega : 0 < 3+(5*ms.length+1)+1+1+1)
    unfold priorityCost tabCost
    omega
  have hh := hs.room
  have hb : ms.length ≤ B := by omega
  let v := write m 2 ms.length
  have hw : Draft m v := (Draft.refl _).temp hs _ (by decide)
  have h₀ : TabState m out 0 (write v 1 0) :=
    ⟨hw.temp hs _ (by decide),write_eq ..,(write_ne (by decide) _ _).trans
      ((write_eq ..).trans hlen.symm),by intro _ hi;omega⟩
  obtain ⟨t,ht,hu⟩ := scanning (b:=reg 2) (i:=1) (TabState m out)
    (fun _ _ _ h => ⟨h.cursor,register (h.size.trans hlen)⟩) hb
    (fun _ hi _ h => priority_step hs hv h rfl hi hd hm hn I) h₀
  obtain ⟨u,hf,hg,hx⟩ := seal_spec (I:=I) hs hu.draft (by decide : Slot 143)
    hu.size (by omega) (fun i hi => hu.data i (hi.trans_eq hlen) hi)
  have hall := ((hv.length (I:=I) (B:=B)).eq (List.length_map _)).assign 2 hb
  exact ⟨u,hall.seq (ht.seq hf),hg,hx⟩

end DSA.RAM.UnitHeap
