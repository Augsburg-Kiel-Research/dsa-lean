/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineNetwork
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Static wiring. No bank offsets or array positions depend on a
mathematical witness. The reduced count is read by the two problem
ports. The two ports for the screening result split it by length. -/

variable {T k t u w : ℕ} {a : Network} {I J : Input} {x y : List ℤ} {p : Cmd}

namespace Network

def ranks := cpu Scatter.restore (cpu Sorting.Ranks.program (cpu Sorting.Padding.program left))
def sizes := cpu Height.program right
def small := fork (fork (cpu Height.prefixCode.program right) ranks) (sizes.drop 1)
def scaled := cpu Peak.program (cpu Order.peakCode.program small)
def data := fork small (fork (scaled.take 1) (scaled.cut .middle false))
def shared := sizes.take 1

def search (x : Network) :=
  let q := x.cut .problem true
  let peak := cpu Peak.peakCode.program (cpu Order.peakCode.program q)
  let input := fork (fork (q.take 1) peak) (q.drop 2)
  cpu Exact.program (cpu Order.exactCode.program input)

def solve (x : Network) :=
  let a := x.cut .problem false
  let b := fork (a.take 5) (fork (search x) (a.drop 5))
  cpu Restore.decoder.program b

def algorithm (p : Cmd) :=
  whenEmpty (cpu empty.program left) (fork shared (solve (cpu p.program data)))

theorem valid (p : Cmd) : (algorithm p).wired = true ∧ (algorithm p).emits = true := by
  constructor <;> rfl

theorem node_count (p : Cmd) : (algorithm p).size ≤ 512 := by
  simp only [algorithm,size,solve,search,data,small,ranks,sizes,scaled,shared,take,drop,cut]
  decide

end Network

theorem front (h : Front I J x y t w) (ht : t ≤ T) (hk : fee T ≤ k) :
    Executes I J T k Network.shared x ∧ Executes I J T k Network.data y := by
  cases h with
  | @run u s r h a f v t₁ t₂ t₃ t₄ t₅ t₆ t₇ h₁ h₂ h₃ h₄ h₅ h₆ h₇ he =>
    have hu := (left I J T k).launchArray h₁ (by omega) hk
    have hs := hu.launch h₂ (by omega) hk
    have hr := hs.launch h₃ (by omega) hk
    have hh := (right I J T k).launchArray h₄ (by omega) hk
    have ha := (right I J T k).launchArray h₅ (by omega) hk
    have hv : volume h ≤ T := h₄.volume.trans (by omega)
    have htail := hh.drop 1 hv hk
    rw [List.drop_one] at htail
    have hdata := (ha.fork hr).fork htail
    have hf := hdata.launch h₆ (by omega) hk
    have hz := hf.launch h₇ (by omega) hk
    have hw : volume v ≤ T := h₇.volume.trans (by omega)
    have hm := hz.cut (c := .middle) trivial hw hk false
    simp only [select,index,Bool.false_eq_true,ite_false,List.size_toArray,he] at hm
    exact ⟨hh.take 1 hv hk,hdata.fork ((hz.take 1 hw hk).fork hm)⟩

theorem back (h : Back x y t w) (ha : Executes I J T k a x) (hx : volume x ≤ T)
    (ht : t ≤ T) (hk : fee T ≤ k) : Executes I J T k (Network.solve a) y := by
  cases h with
  | @run b c d z r t₁ t₂ t₃ t₄ t₅ h₁ h₂ h₃ h₄ h₅ hs =>
    have hg : Good .problem x.toArray := by simpa [Good] using hs
    have hp := ha.cut hg hx hk true
    have hb := ha.cut hg hx hk false
    simp only [select,index,Bool.false_eq_true,ite_false,ite_true] at hp hb
    let q := problem x
    have hq : Executes I J T k (a.cut .problem true) q.toList := hp.asInput rfl
    have hq' := hq.launchArray h₁ (by omega) hk
    have hc := hq'.launch h₂ (by omega) hk
    have hv : volume q.toList ≤ T := (problem_le x).trans hx
    have hi := ((hq.take 1 hv hk).fork hc).fork (hq.drop 2 hv hk)
    have hd := hi.launch h₃ (by omega) hk
    have hz := hd.launch h₄ (by omega) hk
    have ht' : volume (x.drop (2+3*Pipeline.count x)) ≤ T := (volume_drop _ _).trans hx
    have hr := (hb.take 5 ht' hk).fork (hz.fork (hb.drop 5 ht' hk))
    exact hr.launch h₅ (by omega) hk

theorem run_code (h : Run p I J y t w) (ht : base I J t ≤ T) (hk : fee T ≤ k) :
    Executes I J T k (Network.algorithm p) y := by
  unfold base at ht
  cases h with
  | nil he hs =>
    have hh := (left I J T k).launchArray hs (by omega) hk
    exact hh.yes he (by omega) _
  | cons he hf hm hb =>
    obtain ⟨hs,hd⟩ := front hf (T := T) (by omega) hk
    have hu := hd.launch hm (by omega) hk
    have hv := back hb hu (hm.volume.trans (by omega)) (by omega) hk
    exact (hs.fork hv).no he (by omega) _

end DSA.RAM.Peak.Pipeline.Bank
