/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchingCost

@[expose] public section

/-!
# Two matchings by edge contraction

Process the latest pair (a,b) of the second endpoint order first.
If these vertices are already matched, remove their component. If
their partners are c and d, contract the path c-a-b-d to a single
edge c-d. Recursively order the remaining matching, then expand
this edge in whichever orientation occurs. This avoids a separate
cycle-decomposition theorem.
-/

namespace DSA.Join.Matchings
open scoped Classical

variable {α : Type} {P Q R U V : Pairs α} {a b c d : α}

theorem expand (h : Same P ((a,c)::(b,d)::R)) (he : Same ((c,d)::R) (U++(c,d)::V)) :
    Same P (U++(c,a)::(b,d)::V) := by
  intro f hf
  have hh := he f hf
  rw [h f hf]
  simp only [weight_append,weight_cons,hf c a] at *
  omega

theorem solve (h : (vertices P).Perm (vertices Q)) :
    ∃ R, Same P R ∧ Fits Q R := by
  induction Q generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨[],Same.refl _,List.Perm.refl _,fun _ _ => by simp [outer,diff]⟩
    | cons p P => cases p; simp at h
  | cons p Q ih =>
    obtain ⟨a,b⟩ := p
    have ha : a ∈ vertices P := h.mem_iff.mpr (by simp)
    obtain ⟨c,R,hc⟩ := expose ha
    have h₁ : (c::vertices R).Perm (b::vertices Q) := (hc.perm.symm.trans h).cons_inv
    by_cases hcb : c = b
    · subst c
      obtain ⟨S,hs,hq⟩ := ih h₁.cons_inv
      exact ⟨_,hc.trans (hs.prepend a b),hq.prepend _ _⟩
    have hb : b ∈ vertices R := (List.mem_cons.mp (h₁.mem_iff.mpr (by simp))).resolve_left (Ne.symm hcb)
    obtain ⟨d,S,hd⟩ := expose hb
    have ht : Same P ((a,c)::(b,d)::S) := hc.trans (hd.prepend _ _)
    have h₂ : (c::b::d::vertices S).Perm (b::vertices Q) :=
      (List.Perm.cons c hd.perm.symm).trans h₁
    have h₃ : (vertices ((c,d)::S)).Perm (vertices Q) :=
      ((List.Perm.swap _ _ _).trans h₂).cons_inv
    obtain ⟨W,hw,hf⟩ := ih h₃
    obtain ⟨U,V,he|he⟩ := hw.locate
    · subst W
      have hh := expand ht hw
      exact ⟨_,hh,hf.insert (a := a) (b := b) (fun _ => rfl) (hh.perm.symm.trans h)⟩
    · subst W
      have ht' : Same P ((b,d)::(a,c)::S) := by
        intro f hg
        rw [ht f hg]
        simp only [weight_cons]
        omega
      have hw' : Same ((d,c)::S) (U++(d,c)::V) := by
        intro f hg
        rw [← hw f hg,weight_cons,weight_cons,hg d c]
      have hh := expand ht' hw'
      exact ⟨_,hh,hf.insert (a := a) (b := b) (fun _ => diff_symm _ _) (hh.perm.symm.trans h)⟩

theorem pairable (xs : List α) (he : xs.length % 2 = 0) : ∃ P, vertices P = xs := by
  match xs with
  | [] => exact ⟨[],rfl⟩
  | [a] => simp at he
  | a::b::xs =>
    obtain ⟨P,hP⟩ := pairable xs (by simp only [List.length_cons] at he; omega)
    exact ⟨(a,b)::P,by rw [vertices_cons,hP]⟩

theorem two_orders {xs ys : List α} (hp : xs.Perm ys) (he : xs.length % 2 = 0) :
    ∃ P, (vertices P).Perm xs ∧
      (∀ t, Ascending t xs → inner t P ≤ 1) ∧
      (∀ t, Ascending t ys → outer t P false ≤ 3) := by
  obtain ⟨Q,hq⟩ := pairable xs he
  obtain ⟨R,hr⟩ := pairable ys (hp.length_eq ▸ he)
  subst xs ys
  obtain ⟨P,hp',hf⟩ := solve hp
  exact ⟨P,hp'.perm.symm,fun t ht => by rw [← hp'.inner_eq t]; exact inner_one ht,hf.2⟩

end DSA.Join.Matchings
