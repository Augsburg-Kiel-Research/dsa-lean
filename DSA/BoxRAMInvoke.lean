/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTranslateInit

@[expose] public section

/-!
# Invocation rule in the verified array language

Given a derivation of the callee on a standalone input, the caller
may execute the translated block on the corresponding array. The
callee's private memory is returned to zero. No output is exposed to
the environment until the caller chooses to print the result.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def invoke (c : Block 12) := init ▷ liftBlock c ▷ clean

def copy (m : Mem) (xs : List ℤ) := fun i => (filled m xs.reverse i).toNat

theorem copy_at {xs : List ℤ} (m : Mem) (i : ℕ) (h : i < xs.length) :
    copy m xs (m 15+i) = xs[i].toNat := by
  have hh := filled_inside (xs:=xs.reverse) m i (by simpa using h)
  simp only [List.reverse_reverse] at hh
  exact congrArg Int.toNat hh

theorem copy_else {xs : List ℤ} (h : j < m 15 ∨ m 15 + xs.length ≤ j) :
    copy m xs j = m j := by
  rw [copy,filled_outside (by simpa using h),Int.toNat_natCast]

def Fits (B : ℕ) (xs : List ℤ) := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ (B:ℤ)

theorem fits_reverse {xs : List ℤ} (h : Fits B xs) : Fits B xs.reverse :=
  fun x hx => h x (List.mem_reverse.mp hx)

theorem filled_small {xs : List ℤ} (hm : Small B m) (h : Fits B xs) (i : ℕ) :
    0 ≤ filled m xs i ∧ filled m xs i ≤ B := by
  induction xs with
  | nil => simp [filled,hm i]
  | cons x xs ih =>
    rw [filled];split
    · exact h x List.mem_cons_self
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem copy_small {xs : List ℤ} (hm : Small B m) (h : Fits B xs) : Small B (copy m xs) := by
  intro i
  have := filled_small hm (fits_reverse h) i
  unfold copy
  omega

theorem total (B n : ℕ) (hl : ls.length ≤ n) (hm : mass ls ≤ n) :
    240*span B+(density B*n+clearing B ls) ≤ (n+1)*tick B := by
  have h₁ : (ls.length+1)*(80*span B) ≤ (n+1)*(80*span B) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₂ : n ≤ span B*n := Nat.le_mul_of_pos_left _ (span_pos B)
  have h₃ : 512*span B ≤ tick B := by
    have := span_le B
    unfold tick limit
    omega
  apply le_trans _ (Nat.mul_le_mul_left _ h₃)
  unfold clearing density
  linarith [Nat.zero_le (span B),Nat.zero_le (span B*n)]

theorem invoke_spec {c : Block 12} {ys : List ℤ} (J : Words)
    (hl : Layout B I m) (hu : m 15 + n ≤ m 12)
    (h : Exec I c {} s n) (ho : s.out.reverse = ys) (hf : Fits B ys) :
    Runs B J (invoke c) m (copy m ys) (n+1) := by
  intro _ hm t ht
  obtain ⟨v,h₁,hv,hv'⟩ := init_spec (encodeInput J) hl ht hm
  obtain ⟨w,ws,h₂,hw,hw',ha,hb,hc⟩ := simulated hl h (encodeInput J) v [] hv
    hu (by have := hl.top;simp;omega)
  have hh : ws.length ≤ n := by simpa using hb
  obtain ⟨q,h₃,hq,hs,hz⟩ := clean_spec hl hw
    (by have := hl.top;omega) (encodeInput J)
  refine ⟨q,(h₁.seq (h₂.seq h₃)).weaken (total _ _ hh (by simpa [mass] using hc)),
    hq.trans (hw'.trans hv'),?_,copy_small hm hf⟩
  intro i
  have hv : q.mem i = filled m s.out i := by
    rcases lt_or_ge i (m 12) with hi|hi
    · exact hs i hi
    · have hsize : m 15+s.out.length ≤ i := by
        change m 15+s.out.length ≤ m 15+0+n at ha
        simp at ha
        omega
      rw [filled_outside (Or.inr hsize),hl.free i hi,hz i hi];rfl
  subst ys
  simp only [copy,List.reverse_reverse,hv]
  have hx : Fits B s.out := by simpa using fits_reverse hf
  exact (Int.toNat_of_nonneg (filled_small hm hx i).1).symm

end DSA.RAM.Embed
