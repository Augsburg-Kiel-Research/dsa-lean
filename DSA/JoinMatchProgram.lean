/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOddOrder

@[expose] public section

/-!
# Executable contraction of matching edges

Each forward step writes a constant-size instruction containing
the two vertices and their partners. During reconstruction a
single edge is expanded, in whichever orientation is present.
The algorithms also work for repeated vertices.
-/

namespace DSA.Join.Matchings.Code
open scoped Classical

variable {α : Type} [DecidableEq α] {P Q : Pairs α} {a b c d : α}

abbrev Edge (α : Type) := α × α
abbrev Edit (α : Type) := Edge α × Edge α

def touch (a : α) (e : Edge α) := decide (e.1 = a) || decide (e.2 = a)

def chosen (a : α) (P : Pairs α) := (P.filter (touch a)).headD (a,a)

def partner (a : α) (P : Pairs α) :=
  if (chosen a P).1 = a then (chosen a P).2 else (chosen a P).1

def replace (P : Pairs α) (e : Edge α) (L : Pairs α) :=
  P.take (P.idxOf e) ++ (L ++ P.drop (P.idxOf e+1))

def rest (a : α) (P : Pairs α) := replace P (chosen a P) []

theorem decomposition {e : Edge α} (h : e ∈ P) :
    ∃ U V, P = U++e::V ∧ ∀ L, replace P e L = U++(L++V) := by
  refine ⟨P.take (P.idxOf e),P.drop (P.idxOf e+1),?_,fun _ => rfl⟩
  have he := List.idxOf_lt_length_of_mem h
  have hh := List.take_append_drop (P.idxOf e) P
  rw [List.drop_eq_getElem_cons he,List.getElem_idxOf he] at hh
  exact hh.symm

theorem chosen_property (h : a ∈ vertices P) :
    chosen a P ∈ P ∧ ((chosen a P).1 = a ∨ (chosen a P).2 = a) := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp h
  have hm : p ∈ P.filter (touch a) :=
    List.mem_filter.mpr ⟨hp,by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      simp only [touch,Bool.or_eq_true,decide_eq_true_iff]
      exact he.imp Eq.symm Eq.symm⟩
  have hv : chosen a P ∈ P.filter (touch a) := by
    unfold chosen
    cases hh : P.filter (touch a) with
    | nil => rw [hh] at hm; contradiction
    | cons x ys => exact List.mem_cons_self ..
  exact ⟨(List.mem_filter.mp hv).1,by simpa [touch] using (List.mem_filter.mp hv).2⟩

theorem remove (h : a ∈ vertices P) :
    Same P ((a,partner a P)::rest a P) := by
  obtain ⟨hm,he⟩ := chosen_property h
  obtain ⟨U,V,hp,hr⟩ := decomposition hm
  intro f hf
  unfold rest partner
  rw [hr]
  generalize hs : chosen a P = e at he hp ⊢
  obtain ⟨x,y⟩ := e
  simp only [hp,weight_append,weight_cons,List.nil_append]
  split
  · rename_i hx
    rw [hx,add_left_comm]
  · rename_i hx
    have hy : y = a := he.resolve_left hx
    rw [hy,hf a,add_left_comm]

def instruction (P : Pairs α) (e : Edge α) : Edit α :=
  (e,partner e.1 P,partner e.2 (rest e.1 P))

def advance (P : Pairs α) (e : Edge α) :=
  let R := rest e.1 P
  let c := partner e.1 P
  if c = e.2 then R else (c,partner e.2 R) :: rest e.2 R

def write (W : Pairs α) (v : Edit α) : Pairs α :=
  let a := v.1.1
  let b := v.1.2
  let c := v.2.1
  let d := v.2.2
  if c = b then (a,b)::W else if (c,d) ∈ W then
    replace W (c,d) [(c,a),(b,d)] else replace W (d,c) [(d,b),(a,c)]

def contract (P : Pairs α) : Pairs α → Pairs α
  | [] => []
  | e::Q => write (contract (advance P e) Q) (instruction P e)

theorem contract_spec (h : (vertices P).Perm (vertices Q)) :
    Same P (contract P Q) ∧ Fits Q (contract P Q) := by
  induction Q generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨Same.refl _,List.Perm.refl _,fun _ _ => by simp [contract,outer,diff]⟩
    | cons p P => cases p; simp at h
  | cons p Q ih =>
    obtain ⟨a,b⟩ := p
    have ha : a ∈ vertices P := h.mem_iff.mpr (by simp)
    let c := partner a P
    let R := rest a P
    have hc : Same P ((a,c)::R) := remove ha
    have h₁ : (c::vertices R).Perm (b::vertices Q) := (hc.perm.symm.trans h).cons_inv
    let d := partner b R
    let S := rest b R
    rw [contract]
    change Same P (write (contract (if c = b then R else (c,d)::S) Q) ((a,b),c,d)) ∧
      Fits ((a,b)::Q) (write (contract (if c = b then R else (c,d)::S) Q) ((a,b),c,d))
    by_cases hcb : c = b
    · rw [hcb] at h₁ hc
      simp only [write,hcb,↓reduceIte]
      obtain ⟨hs,hq⟩ := ih h₁.cons_inv
      exact ⟨hc.trans (hs.prepend a b),hq.prepend _ _⟩
    have hb : b ∈ vertices R := (List.mem_cons.mp (h₁.mem_iff.mpr
      (by simp))).resolve_left (Ne.symm hcb)
    have hd : Same R ((b,d)::S) := remove hb
    have ht : Same P ((a,c)::(b,d)::S) := hc.trans (hd.prepend _ _)
    have h₂ : (c::b::d::vertices S).Perm (b::vertices Q) :=
      (List.Perm.cons c hd.perm.symm).trans h₁
    have h₃ : (vertices ((c,d)::S)).Perm (vertices Q) :=
      ((List.Perm.swap _ _ _).trans h₂).cons_inv
    simp only [write,hcb,↓reduceIte]
    obtain ⟨hw,hf⟩ := ih h₃
    generalize he : contract ((c,d)::S) Q = W at hw hf ⊢
    by_cases hm : (c,d) ∈ W
    · obtain ⟨U,V,hU,hr⟩ := decomposition hm
      rw [ite_eq_left hm,hr]
      rw [hU] at hw hf
      have hh := expand ht hw
      exact ⟨hh,hf.insert (a := a) (b := b) (fun _ => rfl) (hh.perm.symm.trans h)⟩
    · have hrev : (d,c) ∈ W := by
        obtain ⟨U,V,hU|hU⟩ := hw.locate
        · exact False.elim (hm (by simp [hU]))
        · simp [hU]
      obtain ⟨U,V,hU,hr⟩ := decomposition hrev
      rw [ite_eq_right hm,hr]
      rw [hU] at hw hf
      have ht' : Same P ((b,d)::(a,c)::S) := by
        intro f hg
        rw [ht f hg]
        simp only [weight_cons]
        omega
      have hw' : Same ((d,c)::S) (U++(d,c)::V) := by
        intro f hg
        rw [← hw f hg,weight_cons,weight_cons,hg d c]
      have hh := expand ht' hw'
      exact ⟨hh,hf.insert (a := a) (b := b) (fun _ => diff_symm _ _) (hh.perm.symm.trans h)⟩

end DSA.Join.Matchings.Code
