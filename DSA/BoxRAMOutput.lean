/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMInvoke

@[expose] public section

/-!
# Size of the five output formats in a caller array
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}
variable {W i b' h d : ℕ} {l r' c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {ms : List ℚ} {js : List Recover.Job} {K : Words}

theorem Fits.cons {ys : List ℤ} (h : Fits B ys) (hx : i ≤ B) :
    Fits B ((i:ℤ)::ys) := by
  intro x hm
  rcases List.mem_cons.mp hm with hm|hm
  · subst x
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr hx⟩
  · exact h x hm

theorem Fits.append {ys zs : List ℤ} (h : Fits B ys) (h' : Fits B zs) :
    Fits B (ys++zs) := fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

theorem Fits.nil (B : ℕ) : Fits B [] := by simp [Fits]

theorem Fits.mono {ys : List ℤ} (h : Fits W ys) (hw : W ≤ B) : Fits B ys :=
  fun x hx => ⟨(h x hx).1,(h x hx).2.trans (Int.ofNat_le.mpr hw)⟩

theorem report_fits (h : Marks.short l r' W xs) (hw : 0 < W) (ys : List ℕ) :
    Fits W ((Marks.starts l xs:ℤ)::Marks.report l r' xs ys) := by
  have hh (f : Bool) : f.toNat ≤ W := by cases f <;> first | exact Nat.zero_le _ | exact hw
  have hs : Marks.starts l xs ≤ W := by
    unfold Marks.starts
    split
    · exact (h _ (List.getElem_mem _)).1
    · exact Nat.zero_le _
  refine Fits.cons ?_ hs
  induction ys with
  | nil => exact Fits.nil _
  | cons i ys ih =>
    exact (ih.cons (hh (Marks.status l r' i xs).varies)).cons (hh (Marks.status l r' i xs).used)

theorem dispatch_fits (X : Instance ℕ) (hm : 1+ms.length ≤ W) (xs : List ℕ) :
    Fits W (Dispatch.report X ms xs) := by
  induction xs with
  | nil => exact Fits.nil _
  | cons i xs ih =>
    have hh := (Dispatch.pick_le X i 1 ms).trans hm
    exact (ih.cons ((Dispatch.count_le X i ms).trans (by omega))).cons hh

theorem output_fits (hb : 0 < b') (hw : b' ≤ W) (hd : d+js.length ≤ W)
    (hj : ∀ z ∈ js, Recover.Small l r' c W z) (h : ℕ) :
    Fits W (Recover.output l r' c b' h d js) := by
  induction js generalizing h d with
  | nil => exact Fits.nil _
  | cons z js ih =>
    let k := Recover.number l h d z
    have hh : k ≤ d+1 := by unfold k Recover.number;split <;> omega
    rw [List.length_cons] at hd
    have hk : k+js.length ≤ W := by omega
    have hv := ih hk (fun y hy => hj y (List.mem_cons_of_mem _ hy)) (Recover.far l r' h z)
    exact ((hv.cons ((Nat.mod_lt (c z.2) hb).le.trans hw)).cons (by omega : k ≤ W)).cons
      (hj z List.mem_cons_self).label

theorem paint_fits (X : Instance ℕ) (F : Finset ℕ) (hd : xs.Nodup)
    (hw : F.card+xs.length ≤ W) : Fits W (Rows.painted X F xs) := by
  induction xs with
  | nil => exact Fits.nil _
  | cons i xs ih =>
    rw [List.length_cons] at hw
    rw [Rows.painted_cons X F (List.nodup_cons.mp hd).1]
    exact (ih (List.nodup_cons.mp hd).2 (by omega)).cons
      ((Rows.chosen_le X F xs i).trans (by omega))

theorem words_fits {ps : Strips.Records} (h : ∀ e ∈ ps, e.1 ≤ W ∧ e.2 ≤ W) :
    Fits W (Strips.words ps) := by
  induction ps with
  | nil => exact Fits.nil _
  | cons e ps ih =>
    obtain ⟨hl,hr⟩ := h e List.mem_cons_self
    exact ((ih fun z hz => h z (List.mem_cons_of_mem _ hz)).cons hr).cons hl

end DSA.RAM.Embed
