/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMInput

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r : ℕ} {S : Stream} {m t : Mem}

def empty : Mem := fun _ => 0
def header := set (.lit 0) (.read (.lit 0)) ▷ set (.lit 1) (.read (.lit 1)) ▷
  set (.lit 2) (.read (.lit 2))
def powers := set (.lit 3) (.size (reg 0 * reg 0)) ▷
  set (.lit 4) (power ((reg 0 + E.lit 1) * reg 3)) ▷
  set (.lit 5) (power (reg 0 * reg 3)) ▷ set (.lit 6) (power (reg 3))
def setup := header ▷ powers

theorem header_run (e : Enough B S.rows n) :
    ∃ t, Runs B (S.data n) header empty t 3 ∧ t 0 = S.K ∧ t 1 = S.N ∧ t 2 = n ∧
      ∀ i, 16 ≤ i → t i = 0 := by
  let I := S.data n
  have hh : I.size = S.N*3+3 := Stream.data_length _ _
  have h₀ : Term B I empty (.read (.lit 0)) S.K :=
    (lit 0).read (by omega) (by rw [Stream.load_eq _ _ (by omega)];simp [Stream.field])
  let a := write empty 0 S.K
  have h₁ : Term B I a (.read (.lit 1)) S.N :=
    (lit 1).read (by omega) (by rw [Stream.load_eq _ _ (by omega)];simp [Stream.field])
  let b := write a 1 S.N
  have h₂ : Term B I b (.read (.lit 2)) n :=
    (lit 2).read (by omega) (by rw [Stream.load_eq _ _ (by omega)];simp [Stream.field])
  have hg := (h₀.assign 0 e.count).seq ((h₁.assign 1 e.rows).seq (h₂.assign 2 e.jobs))
  refine ⟨_,hg,?_,?_,?_,?_⟩
  · simp [write,b,a]
  · simp [write,b]
  · simp [write]
  intro i hi
  simp [write,b,a,empty,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]

theorem powers_run (e : Enough B S.rows n) (hk : m 0 = S.K) (hr : m 1 = S.N) (hn : m 2 = n) :
    ∃ t, Runs B (S.data n) powers m t 4 ∧ Config S.rows n t ∧ Keep 3 m t := by
  let I := S.data n
  let K := S.K
  let a := write m 3 (width K)
  let b := write a 4 (states K)
  let c := write b 5 (place K K)
  have hc := register (B := B) (I := I) hk
  have h₀ : Runs B I (set (.lit 3) (.size (reg 0 * reg 0))) m a 1 :=
    (hc.mul hc).size.assign 3 e.width
  have wa : Term B I a (reg 3) (width K) := register (write_eq ..)
  have ka : Term B I a (reg 0) K := register (by simp [a,write,hk,K])
  have h₁ : Runs B I (set (.lit 4) (power ((reg 0+E.lit 1)*reg 3))) a b 1 :=
    (((ka.add (lit 1)).mul wa).pow e.room).assign 4 e.room
  have wb : Term B I b (reg 3) (width K) := register (by simp [b,a,write])
  have kb : Term B I b (reg 0) K := register (by simp [b,a,write,hk,K])
  have hp := e.power (Nat.le_succ S.K)
  have h₂ : Runs B I (set (.lit 5) (power (reg 0*reg 3))) b c 1 :=
    ((kb.mul wb).pow hp).assign 5 hp
  have wc : Term B I c (reg 3) (width K) := register (by simp [c,b,a,write])
  have h₃ := (wc.pow e.base).assign 6 e.base
  have hz := h₀.seq (h₁.seq (h₂.seq h₃))
  refine ⟨_,hz,?_,?_⟩
  · constructor <;> simp [c,b,a,write,hk,hr,hn,K,Stream.rows,radix]
  · exact (((Keep.write (l := 3) m 3 _).update 4 _).update 5 _).update 6 _

structure Prefix (S : Stream) (n r : ℕ) (m : Mem) : Prop where
  cfg : Config S.rows n m
  old : Listed S.rows m r
  blank : Blank S.rows m
  row : m 7 = r

theorem Prefix.stable (h : Prefix S n r m) (g : Keep 8 m t) : Prefix S n r t :=
  ⟨h.cfg.copy (g.mono (k := 7)).before,h.old.stable g,h.blank.stable g,
    (g.before 7 (by decide)).trans h.row⟩

theorem setup_run (e : Enough B S.rows n) :
    ∃ t, Runs B (S.data n) setup empty t 7 ∧ Prefix S n 0 (write t 7 0) := by
  obtain ⟨v,hv,hk,hr,hn,hz⟩ := header_run e
  obtain ⟨u,hu,hc,hg⟩ := powers_run e hk hr hn
  have hw := Keep.write (l := 7) u 7 0
  have he (i : ℕ) (hi : 16 ≤ i) : write u 7 0 i = 0 :=
    (hw.after _ hi).trans ((hg.after _ hi).trans (hz _ hi))
  have hs := hv.seq hu
  refine ⟨u,hs,hc.copy hw.before,?_,?_,write_eq ..⟩
  · intro r hr j _
    have : r = 0 := by omega
    subst r
    rw [he _ (by unfold slot;omega),he _ (by unfold slot;omega)]
    exact ⟨rfl,rfl⟩
  intro q _
  exact he _ (by unfold cell;omega)

end DSA.RAM.Exact
