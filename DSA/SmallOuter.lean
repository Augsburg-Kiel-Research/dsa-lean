/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallVacancy

@[expose] public section

/-!
# Combining disjoint calls of the marked-slot recursion

Each answer contains a ledger of residual jobs and the ordinary boxes.
The ledger remains valid after adjoining the ancestor entries.
-/
namespace DSA.Box.Fine
open Finset

abbrev Output (ι : Type) := Ledger ι × List (List ι)
def data {ι : Type} (out : Output ι) : Cohort ι := ⟨jobs out.1,out.2⟩
def append {ι : Type} (a d : Output ι) : Output ι := (a.1++d.1,a.2++d.2)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s d : ℕ}
    {a u v : Ledger ι} {xs ys zs : List ι}

theorem Valid.combine (h : Valid X b d (a++u)) (g : Valid X b d (a++v))
    (hs : ∀ i ∈ jobs u, ∀ j ∈ jobs v, ¬X.Meet i j) :
    Valid X b d (a ++ (u++v)) := by
  constructor
  · intro i hi
    simp only [names_add,List.mem_append] at hi
    simp only [jobs_add,List.mem_append]
    have h₁ := h.named i
    have h₂ := g.named i
    simp only [names_add,jobs_add,List.mem_append] at h₁ h₂
    tauto
  intro t
  by_cases hv : live X t v = []
  · rw [live_add,live_add,hv,List.append_nil,← live_add]
    exact h.load t
  have hh : 0 < units (active X t) (jobs v) := by
    rw [← live_length]
    exact List.length_pos_iff.mpr hv
  obtain ⟨j,hj,hjt⟩ := units_pos.mp hh
  have hz : live X t u = [] := live_vanish (fun i hi hit => hs i hi j hj
    (X.meet_of_active hit (of_decide_eq_true hjt)))
  rw [live_add,live_add,hz,List.nil_append,← live_add]
  exact g.load t

def Works (X : Instance ι) (b s : ℕ) (a : Ledger ι) (xs : List ι) (r : Output ι) :=
  Correct X b s xs (data r) ∧ Valid X b (cap b s + cap b s) (a++r.1)

theorem works_empty (h : Valid X b (cap b s + cap b s) a) : Works X b s a [] ([],[]) := by
  exact ⟨⟨by simp [data,jobs], by simp [data,Sized],
    by simp [data,jobs,committed]⟩,by simpa⟩

theorem Works.merge {r w : Output ι} (h : Works X b s a xs r) (g : Works X b s a ys w)
    (hp : (xs++ys).Perm zs) (hs : ∀ i ∈ xs, ∀ j ∈ ys, ¬ X.Meet i j) :
    Works X b s a zs (append r w) := by
  have hm := h.1.join g.1 hp
  have he : data (append r w) = (data r).join (data w) := by simp [data,append,Cohort.join]
  exact ⟨he.symm ▸ hm,h.2.combine g.2 fun i hi j hj =>
    hs i (h.1.residual_mem hi) j (g.1.residual_mem hj)⟩

def gaps (X : Instance ι) (ms : List ℚ) (solve : List ι → Output ι) :
    ℕ → List ι → Output ι
  | 0, _ | _, [] => ([],[])
  | n+1, j::ys =>
    let p : ι → Bool := fun i => decide (key ms (X.start i) = key ms (X.start j))
    append (solve ((j::ys).filter p)) (gaps X ms solve n ((j::ys).filter fun i => !p i))

theorem gaps_spec {ms : List ℚ} {solve : List ι → Output ι}
    (hc : Valid X b (cap b s + cap b s) a)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → key ms t = key ms (X.start i))
    (hsolve : ∀ (k : List ℚ) (ys : List ι), ys.Sublist xs →
      (∀ i ∈ ys, key ms (X.start i) = k) → Works X b s a ys (solve ys)) :
    Works X b s a xs (gaps X ms solve xs.length xs) := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs →
      Works X b s a ys (gaps X ms solve n ys) from
    this xs.length xs le_rfl (List.Sublist.refl _)
  intro n
  induction n with
  | zero =>
    intro ys h _
    have he : ys = [] := by simpa using h
    rw [he,gaps]
    exact works_empty hc
  | succ n ih =>
    intro ys hlen hsub
    cases ys with
    | nil => exact works_empty hc
    | cons j ys =>
      let k := key ms (X.start j)
      let p : ι → Bool := fun i => decide (key ms (X.start i) = k)
      have hyes := hsolve k ((j::ys).filter p) (List.filter_sublist.trans hsub)
        (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hl := shorter (xs := j::ys) (i := j) (p := p) (by simp) (by simp [p,k])
      have hno := ih ((j::ys).filter fun i => !p i) (by omega) (List.filter_sublist.trans hsub)
      rw [gaps]
      apply hyes.merge hno (List.filter_append_perm p (j::ys))
      intro i hi z hz hm
      obtain ⟨t,hat,hzt⟩ := (X.meet_iff).mp hm
      obtain ⟨ha',ha''⟩ := List.mem_filter.mp hi
      obtain ⟨hz',hz''⟩ := List.mem_filter.mp hz
      have he := (hk z (hsub.subset hz') t hzt).symm.trans (hk i (hsub.subset ha') t hat)
      have he' : p z = p i := by simp [p, he]
      simp [he',ha''] at hz''

end DSA.Box.Fine
