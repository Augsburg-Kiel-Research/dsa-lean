/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPages

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

theorem distinct (a : ℕ) (t : Fin 8) : Function.Injective (cell a 0 t) := by
  intro i j e
  unfold cell at e
  omega

theorem away (hx : afterTmp N R ≤ x) (t : Fin 8) (b : Bool) (i : ℕ) :
    cell (side b x) 0 t i ≠ 51 := by
  have hh : start 0 t % 32 ≠ 19 := (by decide : ∀ t, start 0 t % 32 ≠ 19) t
  unfold afterTmp basePtr loc at hx
  unfold cell side
  split <;> omega

theorem subArea (t : Fin 8)
    (h : Area (moved (cell d 0 t) (width l k R t)) m n) :
    Area (target d l k R) m n := by
  apply h.mono
  rintro j (rfl|⟨i,hi,e⟩)
  · exact .inl rfl
  · exact .inr ⟨_,i,hi,e⟩

theorem Plan.field (h : Plan N R l k x b o m) (hm : Small B m) (I : Words) (t : Fin 8) :
    ∃ n, Runs B I (sendField b o t) m n (3*width l k R t+2) ∧
       Transferred m (cell (side b x) 0 t) (fun i => m (cell (side (!b) x) o t i))
         (width l k R t) n := by
  apply transfer_spec B I _ _ (distinct _ _) (away h.room t b) (h.bound hm t)
    (fun _ _ => hm _) _ _ (fits b o t).1 (fits b o t).2.1 (fits b o t).2.2
  · intro v ha
    exact (h.stable (subArea t ha)).term t
  · intro v ha i hi e
    have hu := subArea t ha
    have hp := (h.stable hu).pointer
    exact ⟨term_cell b 0 t hp e,(term_cell (!b) o t hp e).get
      (hu _ (disjoint h.room h.small h.few hi))⟩

def toll (l k R : ℕ) : List (Fin 8) → ℕ
  | [] => 0
  | t::ts => 3*width l k R t + 2 + toll l k R ts

theorem Plan.fields (h : Plan N R l k x b o m) (hm : Small B m) (hv : Exact.Valid B I)
    (ts : List (Fin 8)) :
    ∃ n, Runs B I (sendFields b o ts) m n (toll l k R ts) ∧
      Area (target (side b x) l k R) m n ∧
      ∀ t i, i < width l k R t → n (cell (side b x) 0 t i) =
        if t ∈ ts then m (cell (side (!b) x) o t i) else m (cell (side b x) 0 t i) := by
  induction ts generalizing m with
  | nil => exact ⟨m,Runs.skip B I _,Area.refl _ _,by simp⟩
  | cons u ts ih =>
    obtain ⟨v,hu,ha⟩ := h.field hm I u
    have hp := subArea u ha.area
    obtain ⟨z,hz,hb,he⟩ := ih (h.stable hp) (remains_small hu hv hm)
    refine ⟨z,hu.seq hz,hp.trans hb,?_⟩
    intro t i hi
    rw [he t i hi,hp _ (disjoint h.room h.small h.few hi)]
    simp only [List.mem_cons]
    by_cases ht : t = u
    · subst t
      rw [ha.exact i hi]
      simp
    · have stay : v (cell (side b x) 0 t i) = m (cell (side b x) 0 t i) := by
        apply ha.area
        rintro (e|⟨j,hj,e⟩)
        · exact away h.room t b i e
        · exact ht (different e)
      rw [stay]
      simp only [ht,false_or]

def charge (l k R : ℕ) := 3*(l+k+R)+34

theorem carry_spec (h : Plan N R l k x b o m) (hm : Small B m) (hv : Exact.Valid B I) :
    ∃ n, Runs B I (carry b o) m n (charge l k R) ∧
      Area (target (side b x) l k R) m n ∧
      ∀ t i, i < width l k R t →
        n (cell (side b x) 0 t i) = m (cell (side (!b) x) o t i) := by
  obtain ⟨n,hn,ha,he⟩ := h.fields hm hv [0,1,2,3,4,5,6,7]
  refine ⟨n,hn.weaken ?_,ha,?_⟩
  · simp [charge,toll,width]
    omega
  · intro t i hi
    exact (he t i hi).trans (ite_eq_left ((by decide : ∀ t : Fin 8, t ∈ [0,1,2,3,4,5,6,7]) t))

end Frames
end DSA.RAM.Grouping
