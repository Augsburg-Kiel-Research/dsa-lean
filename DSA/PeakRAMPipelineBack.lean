/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineFront
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The first emitted word supplies the reduced job count. The first
integer run measures the peak. The second uses that single word to
choose the search range. -/

variable {n d B t w : ℕ} {ε : ℚ} {ys zs : List ℤ} {X : Instance (Fin n)}

def count (ys : List ℤ) := (ys.headD 0).toNat
def problem (ys : List ℤ) := Nominal.firstPart (count ys) ys
def insert (ys z : List ℤ) := Nominal.insertOutput (Nominal.lastPart (count ys) ys) z

inductive Back (ys : List ℤ) : List ℤ → ℕ → ℕ → Prop where
  | run {a b c z r : List ℤ} {t₁ t₂ t₃ t₄ t₅ : ℕ}
    (pairs : Call Order.peakCode.program (problem ys) a t₁)
    (peak : Call Peak.peakCode.program a.toArray b t₂)
    (triples : Call Order.exactCode.program (Order.withParameter (problem ys) b) c t₃)
    (solve : Call Exact.program c.toArray z t₄)
    (decode : Call Restore.decoder.program (insert ys z) r t₅)
    (safe : ∃ q : ℕ, ys[0]? = some (q:ℤ) ∧ 2+3*q ≤ ys.length) :
    Back ys r (t₁+t₂+t₃+t₄+t₅)
      (inputLength (problem ys) + volume a + inputLength (Order.withParameter (problem ys) b)
        + volume c + inputLength (insert ys z))

theorem problem_le (ys : List ℤ) : inputLength (problem ys) ≤ volume ys := by
  rw [problem,Nominal.firstPart,inputLength,List.toList_toArray]
  exact volume_take ys _

theorem insert_le (ys zs : List ℤ) : inputLength (insert ys zs) ≤ volume ys + volume zs := by
  let bs := Nominal.lastPart (count ys) ys
  change inputLength (Nominal.insertOutput bs zs) ≤ _
  rw [inputLength,Nominal.insertOutput,List.toList_toArray]
  change volume _ ≤ _
  rw [volume_append,volume_append]
  have hh : volume bs ≤ volume ys := volume_drop ys _
  have := volume_split bs 5
  omega

theorem replace_le (I : Input) (ys : List ℤ) :
    inputLength (Order.withParameter I ys) ≤ inputLength I + volume ys := by
  rw [inputLength,Order.withParameter,List.toList_toArray]
  change volume _ ≤ volume I.toList + _
  rw [volume_append,volume_append]
  have := volume_split I.toList 1
  have hh := volume_drop (I.toList.drop 1) 1
  rw [List.drop_drop,show 1+1 = (2:ℕ) by rfl] at hh
  omega

theorem Back.traffic (h : Back ys zs t w) : w + volume zs ≤ 3*(volume ys + t) := by
  cases h with
  | @run a b c z r t₁ t₂ t₃ t₄ t₅ h₁ h₂ h₃ h₄ h₅ _ =>
    have := h₁.volume
    have := h₂.volume
    have := h₃.volume
    have := h₄.volume
    have := h₅.volume
    have := insert_le ys z
    have := replace_le (problem ys) b
    have := problem_le ys
    omega

theorem count_eq {A : Machine.SweepTape.Projection n} {hd : 0 < d}
    (h : Nominal.firstPart A.m ys = Restore.prepared A hd) : count ys = A.m := by
  have he := congrArg (fun I : Input => I.toList.headD 0) h
  have hx : 2+3*A.m = (1+3*A.m)+1 := by omega
  have hh : ys.headD 0 = (A.m:ℤ) := by
    cases ys <;> simpa [Nominal.firstPart,hx,Restore.prepared,Order.Sheet.input_eq] using he
  rw [count,hh,Int.toNat_natCast]

variable [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
theorem back {A : Machine.SweepTape.Projection n} {c : Restore.Encoding X d A} {hd : 0 < d}
    (h : Nominal.Finished X ε hd A c B ys) :
    ∃ (y : Fin n → ℕ) (H : ℝ) (t w : ℕ), Back ys (output y) t w ∧
      t ≤ Restore.searchTime n d + Restore.work n d B ∧
      (∀ i, y i ≤ 64*n^2*d) ∧ X.Approx (1+ε) (fun i => (Near.step X d:ℝ)*y i) H := by
  obtain ⟨hi,ho,ht,_,hr,hw,y,H,hy,hu,hv⟩ := h
  obtain ⟨ha,hb,hc,hz,_,he,_⟩ := ho
  have h₁ := Call.of_run ha
  have h₂ := Call.of_run hb
  have h₃ := Call.of_run hc
  have h₄ := Call.of_run hz
  have h₅ := Call.of_run hr
  rw [hy] at h₅
  have hh : problem ys = Nominal.firstPart A.m ys := by rw [problem,count_eq hi]
  have hs : ∀ z, insert ys z = Nominal.insertOutput (Nominal.lastPart A.m ys) z := by
    intro z;rw [insert,count_eq hi]
  have safe : ∃ q : ℕ, ys[0]? = some (q:ℤ) ∧ 2+3*q ≤ ys.length := by
    have he := congrArg (fun I : Input => I[0]?) hi
    have hl := congrArg Array.size hi
    simp [Nominal.firstPart,Restore.prepared,Order.Sheet.input_eq,output] at hl
    have hx : 2+3*A.m = (1+3*A.m)+1 := by omega
    refine ⟨A.m,?_,by omega⟩
    cases ys with
    | nil => simp [Nominal.firstPart,hx,Restore.prepared,Order.Sheet.input_eq] at he
    | cons x xs =>
      simp [Nominal.firstPart,hx,Restore.prepared,Order.Sheet.input_eq] at he
      simp [he]
  have hu' := Back.run (ys := ys) (by rw [hh];exact h₁) h₂ (by rw [hh];exact h₃) h₄
    (by rw [hs];exact h₅) safe
  exact ⟨y,H,_,_,hu',Nat.add_le_add (he.trans ht) hw,hu,hv⟩

theorem core {p : Cmd} (hp : Kernel p) (X : Instance (Fin n)) (he : 0 < ε)
    (h1 : ε ≤ 1) (hd : 1/ε ≤ d) :
    ∃ (ys : List ℤ) (y : Fin n → ℕ) (H : ℝ) (t u w : ℕ),
      Call p.program (encodeInput (Init.data X d)) ys t ∧ Back ys (output y) u w ∧
      t ≤ budget p n d ∧ u ≤ Restore.searchTime n d + Restore.work n d (Init.bound n d) ∧
      (∀ i, y i ≤ 64*n^2*d) ∧ X.Approx (1+ε) (fun i => (Near.step X d:ℝ)*y i) H := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨A,c,v,ys,x,hh,hx,hb⟩ := hp X he h1 hd
  obtain ⟨s,hs,ho,_,_⟩ := hh ((Init.enough n hd').valid X hd') (fun _ => Nat.zero_le _)
    {} (fun _ => rfl)
  obtain ⟨ha,he,ht⟩ := executes hs
  have ha' := Call.of_run ha
  have hres : s.out.reverse = ys := ho
  rw [he,hres] at ha'
  obtain ⟨y,H,u,w,hu,hw,hy,hv⟩ := back hb
  refine ⟨ys,y,H,_,u,w,ha',hu,ht.trans ?_,hw,hy,hv⟩
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx))

end DSA.RAM.Peak.Pipeline
