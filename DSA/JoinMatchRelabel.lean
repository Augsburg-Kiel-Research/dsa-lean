/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchProgram

@[expose] public section

/-!
# Relabeling the matching computation

Proofs over abstract vertices apply to the tape representation
by transporting along an embedding. The contraction tests use
only equality, so they commute with every such change of labels.
-/

namespace DSA.Join.Matchings.Code
open scoped Classical

variable {α β : Type} [DecidableEq α] [DecidableEq β] (f : α ↪ β)

def edgeMap (f : α ↪ β) : Edge α ↪ Edge β where
  toFun p := (f p.1,f p.2)
  inj' := by
    intro x y he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he))

theorem index_map (xs : List α) (a : α) : (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons]
    simp [ih]

theorem replace_map (P Q : Pairs α) (e : Edge α) :
    replace (P.map (edgeMap f)) (edgeMap f e) (Q.map (edgeMap f)) =
      (replace P e Q).map (edgeMap f) := by
  simp [replace,index_map]

theorem chosen_map (a : α) (P : Pairs α) :
    chosen (f a) (P.map (edgeMap f)) = edgeMap f (chosen a P) := by
  have he : touch (f a) ∘ edgeMap f = touch a := by
    funext p
    apply Bool.eq_iff_iff.mpr
    change touch (f a) (f p.1,f p.2) = true ↔ _
    simp [touch]
  rw [chosen,List.filter_map,he,chosen]
  cases P.filter (touch a) <;> rfl

theorem partner_map (a : α) (P : Pairs α) :
    partner (f a) (P.map (edgeMap f)) = f (partner a P) := by
  rw [partner,chosen_map,partner]
  change (if f (chosen a P).1 = f a then f (chosen a P).2 else f (chosen a P).1) = _
  simp only [f.injective.eq_iff]; split <;> rfl

theorem rest_map (a : α) (P : Pairs α) :
    rest (f a) (P.map (edgeMap f)) = (rest a P).map (edgeMap f) := by
  rw [rest,chosen_map]
  exact replace_map f P [] _

theorem advance_map (P : Pairs α) (e : Edge α) :
    advance (P.map (edgeMap f)) (edgeMap f e) = (advance P e).map (edgeMap f) := by
  obtain ⟨a,b⟩ := e
  change advance _ (f a,f b) = _
  simp only [advance,partner_map,rest_map,f.injective.eq_iff]
  split <;> rfl

theorem write_map (P : Pairs α) (e u : Edge α) :
    write (P.map (edgeMap f)) (edgeMap f e,edgeMap f u) = (write P (e,u)).map (edgeMap f) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := u
  change write _ ((f a,f b),f c,f d) = _
  have hm : (f c,f d) ∈ P.map (edgeMap f) ↔ (c,d) ∈ P :=
    by change edgeMap f (c,d) ∈ P.map (edgeMap f) ↔ _; exact List.mem_map_of_injective (edgeMap f).injective
  simp only [write,hm,f.injective.eq_iff]
  split
  · rfl
  · split
    · exact replace_map f P [(c,a),(b,d)] (c,d)
    · exact replace_map f P [(d,b),(a,c)] (d,c)

theorem contract_map (P Q : Pairs α) :
    contract (P.map (edgeMap f)) (Q.map (edgeMap f)) = (contract P Q).map (edgeMap f) := by
  induction Q generalizing P with
  | nil => rfl
  | cons e Q ih =>
    rw [List.map_cons,contract,contract,advance_map,ih]
    obtain ⟨a,b⟩ := e
    change write _ ((f a,f b),partner (f a) (P.map (edgeMap f)),
      partner (f b) (rest (f a) (P.map (edgeMap f)))) = _
    rw [partner_map,rest_map,partner_map]
    exact write_map f _ (a,b) (partner a P,partner b (rest a P))

omit [DecidableEq α] [DecidableEq β] in
theorem vertices_map (P : Pairs α) :
    vertices (P.map (edgeMap f)) = (vertices P).map f := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨a,b⟩ := e
    change vertices ((f a,f b)::P.map (edgeMap f)) = _
    simp [ih]

end DSA.Join.Matchings.Code
