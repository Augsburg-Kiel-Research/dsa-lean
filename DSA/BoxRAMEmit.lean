/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUpdate

@[expose] public section

/-!
# Internal row numbers and the recovery loop

The division charge uses the actual signed remainder. Both the
address and the component number take at most one word.
-/
namespace DSA.RAM.Recover
open Block
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}
variable {a h : ℕ} {z : Job} {js : List Job} {I : Input}
variable {s t : Store}
open Strips (width narrow two)

def emit : Cmd :=
  .atom (.intBinary .mod 11 11 4) ▷ .atom (.emit 8) ▷ .atom (.emit 5) ▷ .atom (.emit 11)

theorem emit_spec (hs : Ready I b a h d s) (hv : Loaded l r c z s)
    (hz : Small l r c W z) (hd : d ≤ W) (hb : b ≤ W) (hp : 0 < b) :
    ∃ t, Exec I emit s t (12*width W+3*width W*logs W) ∧ Ready I b a h d t ∧
      t.out = (tag c b d z.2).reverse ++ s.out := by
  let i := z.2
  let u := s.put 11 (c i % b:ℕ)
  let v := u.send i
  let w := v.send d
  have he := Exec.binary I s .mod 11 11 4 (by rw [hs.size];simp [hp.ne'])
  rw [hv.row,hs.size,show evaluateInt .mod (c z.2) b = (c z.2 % b:ℕ) by simp [evaluateInt]] at he
  have hf := Exec.emit I u 8
  have hg := Exec.emit I v 5
  have hh := Exec.emit I w 11
  rw [show u.reg 8 = z.2 by simp [u,Frame.put,Function.update,hv.label]] at hf
  rw [show v.reg 5 = d by simp [v,u,Frame.put,Frame.send,Function.update,hs.count]] at hg
  rw [show w.reg 11 = (c z.2 % b:ℕ) by simp [w,v,u,i,Frame.put,Frame.send]] at hh
  refine ⟨_,(he.seq (hf.seq (hg.seq hh))).weaken ?_,?_,rfl⟩
  · have := mod_price hz.row hb hp
    have := narrow hz.label
    have := narrow hd
    have := narrow ((Nat.mod_lt (c z.2) hp).le.trans hb)
    have := two W
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [v,u,w,Frame.send,Frame.put,Function.update,hs.zero,hs.one,hs.addr,
        hs.span,hs.size,hs.count,hs.endAt]

def body : Cmd := load ▷ update ▷ emit
def guard : Test 12 := ⟨.less,2,3⟩
def scan : Cmd := .loop guard body

theorem number_le (l : ℕ → ℕ) (h d : ℕ) (z : Job) : number l h d z ≤ d+1 := by
  unfold number;split <;> omega

theorem far_le (hz : Small l r c W z) (hh : h ≤ W) : far l r h z ≤ W := by
  unfold far;split
  · exact hz.stop
  · exact max_le hh hz.stop

theorem scan_spec (hb : b ≤ W) (hp : 0 < b) (hi : I.size ≤ W) (hd : d ≤ a)
    (hh : h ≤ W) (hs : Ready I b a h d s) (he : a + 5*js.length = I.size)
    (ht : Strips.Stream I a (payload l r c js)) (hw : ∀ z ∈ js, Small l r c W z) :
    ∃ t, Exec I scan s t ((js.length+1)*clock W) ∧
      t.out = (output l r c b h d js).reverse ++ s.out := by
  induction js generalizing s a d h with
  | nil =>
    have hz : a = I.size := by simpa using he
    have h₀ : guard.eval s = false := by simp [guard,Test.eval,compareInt,hs.addr,hs.span,hz]
    refine ⟨s,(Exec.done h₀).weaken ?_,rfl⟩
    simp only [Test.cost,guard,hs.addr,hs.span,hz,List.length_nil,zero_add,one_mul]
    have := clock_le W
    have := narrow hi
    have := two W
    omega
  | cons z js ih =>
    rw [List.length_cons] at he
    have h₀ : a < I.size := by omega
    obtain ⟨hg,hc⟩ := counter_test h₀.le hs.addr hs.span
    have hz := hw z List.mem_cons_self
    obtain ⟨u,h₁,hu,hv,ho,ht'⟩ := load_spec hs hi hz ht
    obtain ⟨v,h₂,hv',hw',ho'⟩ := update_spec hu hv hz (by omega) hh
    have hn := number_le l h d z
    obtain ⟨w,h₃,hw'',ho''⟩ := emit_spec hv' hw' hz (by omega) hb hp
    obtain ⟨t,h₄,hto⟩ := ih (by omega) (far_le hz hh) hw'' (by omega) ht'
      (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    refine ⟨t,(Exec.more (hg.mpr h₀) (h₁.seq (h₂.seq h₃)) h₄).weaken ?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul (js.length+1)]
      have := narrow hi
      have := two W
      have hh' := Nat.le_mul_of_pos_right (width W) (logs_pos W)
      unfold clock
      rw [mul_assoc 3,mul_assoc 128]
      omega
    · rw [hto,ho'',ho',ho,output,List.reverse_append,List.append_assoc]

end DSA.RAM.Recover
