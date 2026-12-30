/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import DSA
meta import DSA
open DSA

namespace Regression

def empty : Instance (Fin 0) where
  start := Fin.elim0
  stop := Fin.elim0
  height := Fin.elim0
  valid i := Fin.elim0 i
  pos i := Fin.elim0 i

#guard empty.peak == 0
#guard (empty.rationalSearch []).map Prod.fst == some 0

/-- Two jobs touch at time one, and a third spans the whole period. -/
def touching : Instance (Fin 3) where
  start i := if i.val = 1 then 1 else 0
  stop i := if i.val = 0 then 1 else 2
  height i := if i.val = 2 then 1 else 1/2
  valid i := by
    split <;> split <;> norm_num
    omega
  pos i := by split <;> norm_num

#guard touching.peak == 3/2
#guard (touching.rationalSearch (List.finRange 3)).map Prod.fst == some (3/2)
#guard (touching.rationalSearch (List.finRange 3)).map (fun p => p.2 0 == p.2 1) == some true

/-- Identical requests are distinct vertices. -/
def duplicates : Instance (Fin 3) where
  start _ := -1
  stop _ := 1
  height _ := 1
  valid _ := by norm_num
  pos _ := by norm_num

#guard duplicates.peak == 3
#guard (duplicates.exactSearch (fun _ => 1) [2,0,1]).map Prod.fst == some 3
#guard (Sweep.solve duplicates.Meet (fun _ => 1) 2 [0,1,2]).isNone

end Regression

namespace Regression
open DSA.Machine Turing.MultiTapeTM

#guard check (3/2, rows touching, [1,1,0])
#guard !check (3/2, rows touching, [1,1])
#guard !check (3/2, rows touching, [1,1,0,0])
#guard !check (3/2, rows touching, [1,1,1])
#guard !check (3, rows duplicates, [0,0,2])
#guard check (3, rows duplicates, [0,2,1])
#guard check (0, rows empty, [])
#guard !check (-1, rows empty, [])
#guard peakTape (input (1/8) touching) == encRat (3/2)
#guard finish (rows empty, []) == []
#guard finish (rows touching, [1/2,1/2,0]) == [1/2,1/2,0]
#guard finish (rows duplicates, [1/2,3/2,5/2]) == [0,1,2]

end Regression

namespace Regression
open DSA.Machine

/-- Exercise the full theorem on the empty family without evaluating
the double exponential parameter bound. -/
example (ε : ℚ) (he : 0 < ε) (h1 : ε ≤ 1) :
    allocate (input ε empty) = output (fun _ : Fin 0 => 0) := by
  obtain ⟨y,_,heq,_⟩ := allocate_spec empty ε he h1
  exact heq.trans (congrArg output (funext fun i => Fin.elim0 i))

example : ∃ y : Fin 3 → ℚ,
    allocate (input (1/3) duplicates) = output y ∧
    (∀ i, ∃ b : ℕ, y i = b) ∧ duplicates.Fits (fun i => (y i : ℝ)) 4 := by
  obtain ⟨y,C,h,hf,hb,hi⟩ := allocate_spec duplicates (1/3) (by norm_num) (by norm_num)
  refine ⟨y,h,hi ⟨fun _ => 1,fun i => by simp [duplicates]⟩,hf.mono ?_⟩
  have hh : duplicates.Fits (fun i => i.val) 3 := by
    refine ⟨by norm_num,fun _ => by positivity,?_,?_⟩
    · intro i
      simp only [duplicates,Rat.cast_one]
      exact_mod_cast (show i.val + 1 ≤ 3 from i.isLt)
    · intro i j hn _
      simp only [duplicates,Rat.cast_one]
      rcases lt_or_gt_of_ne hn with hl | hl
      · exact Or.inl (by exact_mod_cast (show i.val + 1 ≤ j.val from hl))
      · exact Or.inr (by exact_mod_cast (show j.val + 1 ≤ i.val from hl))
  exact (hb _ _ hh).trans (by norm_num)

end Regression

namespace Regression
open DSA.Machine
def tinyParameter : ℚ := 1/1000
def tinyItem (n : ℕ) (s e : ℚ) : Boxing.Item := ((s,e,tinyParameter^40),n)
#guard Tiny.solve (tinyParameter,[]) == []
#guard (Tiny.solve (tinyParameter,[tinyItem 0 0 1,tinyItem 1 1 2,tinyItem 2 0 2])).map Prod.fst == [(0,2,tinyParameter^18)]
#guard (Tiny.solve (tinyParameter,[tinyItem 0 0 1,tinyItem 1 1 2])).map Prod.fst == [(0,1,tinyParameter^18),(1,2,tinyParameter^18)]
end Regression

namespace Regression
open DSA.Machine DSA.Box.Sharp

#guard chooseOrder 0 == 2
#guard chooseOrder 31 == 64
#guard tallest (rows empty) == 0
#guard tallest (rows touching) == 1
#guard Boxing.sharp (rows empty) == []
#guard check (12, rows duplicates, Boxing.sharp (rows duplicates))
#guard check (12, rows touching, Boxing.sharp (rows touching))

end Regression

namespace Regression
open DSA.Machine

#guard Near.allocate (1/3,rows empty) == (0,[])
#guard Near.step touching 2 == 1/64
#guard Near.exponent (1/4) 1 1 == -7
#guard Near.right touching 0 == Near.left touching 1
#guard !(decide ((Near.compact touching 2).Meet 0 1))
#guard (Near.compact touching 2).peak == 96
#guard (Near.solveRows (rows duplicates)).length == 3
#guard check (3,rows duplicates,Near.solveRows (rows duplicates))
#guard Join.Example.original.peak == Join.Example.joined.peak

end Regression

namespace Regression
open DSA.RAM

def indirect : Program := ⟨3, #[
  .inputWord 1 0, .intConst 2 7, .storeInt 1 2, .loadInt 1 1, .emit 1, .halt]⟩

#guard (runFor indirect #[31] 6).status == .halted
#guard result (runFor indirect #[31] 6) == [7]
#guard (runFor indirect #[31] 6).touchedInt == {31}
#guard (runFor indirect #[31] 6).time < (runFor indirect #[65536] 6).time
#guard (runFor indirect #[-1] 6).faultReason == some .negativeAddress
#guard (runFor indirect #[] 6).faultReason == some .inputLabelOutOfBounds
#guard (runFor indirect #[31] 6).time == (runFor indirect #[31] 50).time
#guard (runFor ⟨1, #[.intBinary .div 0 0 0]⟩ #[] 1).faultReason == some .zeroDivisor

end Regression

namespace Regression
open DSA.RAM
#guard result (runFor compareProgram (words (-7/13) (-6/13)) 13) == [1]
#guard result (runFor compareProgram (words (1/3) (2/6)) 13) == [0]
#guard result (runFor compareProgram (words (4/7) (5/9)) 13) == [0]
end Regression

namespace Regression
open DSA.Machine
#guard Boxing.Fine.pack (rows empty) == []
#guard (Boxing.Fine.pack (rows duplicates)).length == 3
end Regression

namespace Regression
open DSA.RAM.Network
#guard sort (fun x : ℚ => x) 3 [7/8,-9/2,1/3,1/3,-3,17/9,1/6] ==
  [-9/2,-3,1/6,1/3,1/3,7/8,17/9]
#guard sort (fun x : ℚ => x) 0 [] == []
end Regression

namespace Regression
open DSA.Project.Pivot

#guard select [] 1 == []
#guard select [(0,1,1),(1,2,1)] 0 == [0,1]
#guard select [(0,1,1),(0,1,1)] 1 == [0]
#guard select [(0,3,2),(1,2,2),(2,3,1)] 1 == [1]
#guard test [(0,1,1),(1,2,1)] 2 0 0 1
#guard !test [(0,1,2),(1,2,2),(0,2,1)] 2 1 0 1
#guard test [(0,1,2),(1,2,2),(0,2,1)] 2 1 1 1
#guard test [(0,1,2),(1,2,2),(0,2,1)] 2 1 0 2

end Regression

namespace Regression
open DSA.RAM
#guard result (runFor Round.program #[19,3,1] 15) == [4]
#guard result (runFor Round.program #[21,3,0] 15) == [7]
#guard result (runFor Round.program #[3,5,-4] 15) == [10]
#guard result (runFor Round.program #[1,1,1000000000] 15) == [1]
#guard (runFor Round.program #[1,1,1000000000] 15).time < 250
end Regression

namespace Regression
open DSA.RAM
#guard result (runFor Round.levelProgram #[18,3] 9) == [2]
#guard result (runFor Round.levelProgram #[1,1] 9) == [0]
#guard result (runFor Round.levelProgram #[3,4] 9) == [-1]
#guard result (runFor Round.levelProgram #[1,8] 9) == [-4]
end Regression

namespace Regression
open DSA.RAM
open scoped DSA.RAM.Block

def counting : Block 3 :=
  .atom (.intConst 1 1) ▷ .atom (.inputSize 2) ▷
  .loop ⟨.less,0,2⟩ (.atom (.emit 0) ▷ .atom (.intBinary .add 0 0 1))

#guard result (runFor counting.program #[] 4) == []
#guard (runFor counting.program #[2,1,-1] 16).status == .halted
#guard result (runFor counting.program #[2,1,-1] 16) == [0,1,2]
end Regression

namespace Regression
open DSA.RAM.Scatter
open DSA.RAM
#guard result (runFor restore (input [(2,11),(0,3),(1,3)]) 100) == [3,3,11]
#guard result (runFor restore (input [(0,2)]) 100) == [2]
#guard (runFor restore (input []) 100).status == .halted
#guard result (runFor restore (input (tagged finSumFinEquiv (Near.ends touching))) 1000)
  == [0,2,0,2,4,4]
end Regression

namespace Regression
open DSA.RAM
#guard result (runFor Height.program (Height.input empty 1) 512) == [0]
#guard result (runFor Height.program (Height.input touching 1) 1024) == [-5,16,16,32]
#guard result (runFor Height.program (Height.input touching (1/3)) 1024) == [-7,64,64,128]
end Regression

namespace Regression
open DSA.RAM Sorting

def endpointRun (v : Key) (n : ℕ) :=
  let u := runFor Ranks.program (data v n) 10000
  let z := runFor Scatter.restore (result u).toArray 1000
  (u.status, z.status, result z)

#guard endpointRun (Ranks.endpoint empty) 0 == (.halted, .halted, [])
#guard endpointRun (Ranks.endpoint touching) 6 == (.halted, .halted, [0,2,0,2,4,4])
#guard endpointRun (fun i => ([-(3/2), 5, -(3/2), 0, 1/5] : List ℚ)[i]?.getD 0) 5 ==
  (.halted, .halted, [0,4,0,2,3])
#guard endpointRun (fun _ => 1) 4 == (.halted, .halted, [0,0,0,0])
end Regression

namespace Regression
open DSA.RAM
open DSA.RAM.Grouping

/-- Exercise the compiled subroutines from explicitly initialized RAM cells. -/
def cells (cmd : Exact.Cmd) (input : List (ℕ × ℤ)) (out : List ℕ) :=
  let p := cmd.program
  let st : State p := { intMemory := fun i => (input.lookup i).getD 0 }
  let t := DSA.RAM.run #[] 12000 st
  (t.status,out.map t.intMemory)

/- The reverse scan places 6 then 4 in one row. The third request
opens another one. The old contents of its successor must be erased. -/
#guard cells fitPass
  [(0,10),(5,3),(loc 5 0,1),(loc 5 1,2),(loc 5 2,0),
   (loc 2 0,6),(loc 2 1,7),(loc 2 2,4),(loc 0 1,99),(loc 0 2,99)]
  [1,loc 0 0,loc 0 1,loc 0 2,loc 1 0,loc 1 1,loc 1 2] ==
  (.halted,[2,10,7,0,0,1,0])

/-- An old departure and an old arrival contribute at the same time. -/
def changes : List (ℕ × ℤ) :=
  [(9,64),(30,8),(31,56),(33,6),(34,3),(loc 15 0,1),(loc 15 1,2),(loc 15 2,0),
   (loc 2 0,3),(loc 2 1,4),(loc 2 2,2),(loc 3 0,0),(loc 4 0,17),
   (loc 3 1,17),(loc 4 1,60),(loc 3 2,0),(loc 4 2,12)]

#guard cells cutCode ((32,8)::changes) [38] == (.halted,[17])
#guard cells cutCode ((32,12)::(33,9)::changes) [38] == (.halted,[32])
end Regression

namespace Regression
open DSA.RAM DSA.RAM.UnitHeap

/- A missing last record must not cause a read before the array.
A nonempty array ends with a label, one-based group number and offset. -/
#guard cells Recovery.countGroups [(169,300),(300,0),(170,99)] [170] == (.halted,[0])
#guard cells Recovery.countGroups
  [(169,300),(300,6),(301,2),(302,1),(303,4),(304,0),(305,2),(306,6)]
  [170] == (.halted,[2])

/-- The first record of each band resets the component scan.
Equal start ranks preserve input order. -/
def equalStarts : Instance ℕ where
  start _ := 0
  stop _ := 1
  height _ := 1
  valid _ := by norm_num
  pos _ := by norm_num

#guard Recovery.pending equalStarts (fun _ => 0) (fun i => i + 2) (fun i => i % 2) 1 2 [2,0,1] ==
  [1,1,0,3,1,1,2,0,4,0,0,0,0,2,0]
end Regression

namespace Regression
open DSA.RAM

/-- Full serial execution on the empty instance with accuracy one.
The only emitted word is the common exponent. -/
def ramEmpty := storage.run #[] #[1,1] 128
#guard ramEmpty.ok
#guard ramEmpty.out == [0]
#guard ramEmpty.time == 19
#guard !(storage.run #[] #[1,1] 0).ok
#guard storage.wired
#guard storage.emits
end Regression

namespace Regression
open DSA.Join.Pivot.Outside DSA.Queue.Minimum

/- The best slot need not be the first candidate. One pair touches
at time two and the taller request starts at the shared endpoint. -/
#guard best [(0,2,1),(2,3,7)] == 2
#guard best [] == 0
#guard best [(-5,-1,3),(-4,-2,7)] == -4

/- Strict containment forces distinct labels. Tied starts do not.
Equal lifetimes of different heights need different queues. -/
def nestedJobs : DSA.Queue.Chain :=
  [((0,4,1),0),((1,3,1),1),((0,3,1),2),((1,3,2),3)]
#guard nestedJobs.map (label nestedJobs) == [(1,1),(1,0),(1,0),(2,0)]
end Regression

namespace Regression
open DSA.Batch.Change.Intersections

/- Empty instances, touching intervals and repeated equal intersections.
The two disjoint intersections in the final test require two slots. -/
#guard compute [] == 0
#guard compute [(0,1,true),(1,2,false)] == 0
#guard compute [(0,3,true),(0,3,true),(0,3,false)] == 1
#guard compute [(0,2,true),(0,1,false),(1,2,false)] == 2
end Regression

namespace Regression
open DSA.Hardness

#guard (List.range 4).map (Ranks.digit 11) == [1,1,0,1]
#guard (List.range 5).map (Ranks.classCode 3) == [0,0,0,1,1]

/-- At five rows the isolated padding triple must be counted twice. -/
example : ∃ (q : ℕ) (v : Fin 3 → Fin 5 → Fin q) (w : Fin 5 → ℕ),
    (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
    ∀ M : Finset (Fin 5), (∀ g, Set.InjOn (v g) ↑M) → M.card < q := by
  obtain ⟨q,v,w,_,_,cover,loss⟩ := Parity.obstruction 5
  exact ⟨q,v,w,cover,fun M h => loss M h⟩

example {s t : ℕ} (load : 5*s+6*t = 22) : s = 2 ∧ t = 2 :=
  Swap.unique_counts (by decide : 22 ≤ 22) load (by decide)

example {s t : ℕ} (load : 3*s+4*t = 14) : s = 2 ∧ t = 2 :=
  Swap.fullRoom (h := 3) (by decide) load

end Regression

namespace Regression
open DSA.Hardness DSA.Hardness.Triples

/-- Two contradictory clauses, each repeating its literal three times. -/
def opposing : Formula 2 1 where
  var _ := 0
  want i := decide (i.1 = 0)

#guard (cycle opposing).next (0,2) == (1,0)
#guard (cycle opposing).next (1,2) == (0,0)
#guard (opposing.violated (fun _ => false)).card == 1
#guard (opposing.violated (fun _ => true)).card == 1
#guard (3 ^ Nat.clog 3 (2*21-1) + 1) / 2 == 41
#guard (3 ^ Nat.clog 3 (2*42-1) + 1) / 2 == 122
#guard (List.finRange 3).all (fun g => (values 80 opposing g 121).val == 91)
#guard distinguishedList (fun i : Fin 3 => (if i = 0 then 1 else 0 : Fin 2)) == [0,1,0]

/-- At the first admissible length this formula has a double cover,
but no perfect matching. -/
example : (∃ w : Fin 122 → ℕ, (∀ i, w i ≤ 2) ∧
      ∀ g x, (∑ i, if values 80 opposing g i = x then w i else 0) = 2) ∧
    ∀ B : Finset (Fin 122), (∀ g, Set.InjOn (values 80 opposing g) ↑B) → B.card < 92 := by
  refine ⟨padded_cover 80 opposing, fun B hi => ?_⟩
  have hb : opposing.Bounded 6 := by
    intro v
    exact (Finset.card_filter_le _ _).trans (by simp [Occ])
  obtain ⟨a,ha⟩ := padded_sound 80 opposing hb B hi
  have h : (opposing.violated a).Nonempty := by
    by_cases h : a 0 = true
    · exact ⟨1,by simp [Formula.violated, opposing, h]⟩
    · exact ⟨0,by simp [Formula.violated, opposing, h]⟩
  change (opposing.violated a).card ≤ 3 * (92 - B.card) at ha
  have := Finset.card_pos.mpr h
  omega

end Regression

namespace Regression.TimedPrefix
open DSA.Hardness.Head.Timed

/-- Two prescribed merges, five slots each after the initial slot. -/
def prefixInput := input 2 (a := 2) (by decide)
#guard prefixInput.peak == 70
#guard (List.range 11).all (fun t => prefixInput.load t == 70)
#guard prefixInput.load 11 == 0
#guard (prefixInput.live 0).card == 3
#guard (prefixInput.live 10).card == 5
#guard decide (∀ j ∈ prefixInput.live 10, prefixInput.height j = 14)
#guard prefixInput.stop (current 1) == 6
#guard prefixInput.stop (due 1) == 6
#guard (input 0 (a := 1) (by decide)).peak == 7

end Regression.TimedPrefix

namespace Regression.Ternary
open DSA.Hardness.Prefix

/-- One head merge, followed by two ordinary rounds. -/
def result := build 1 2 1 (by decide)
#guard result.P.T == 21
#guard Fintype.card result.J == 94
#guard Fintype.card result.P.Last == 27
#guard result.P.input.peak == 189
#guard (List.range 22).all (fun t => result.P.input.load t == 189)
#guard result.P.input.load 22 == 0
#guard ((result.P.input.live 21).filter (fun j => result.P.red j)).card == 14

end Regression.Ternary

namespace Regression.Ternary
open DSA.Hardness.Prefix

/-- All fourteen rooms must occur, whatever the integral placement at
the peak. This uses the constructed prefix with two ordinary rounds. -/
example (y : result.J → ℕ) (hp : result.P.Packed y 189) :
    ∃ A : Finset ℕ, Gaps 189 7 (result.P.side y false) A ∧ 14 ≤ A.card := by
  obtain ⟨A,hA,hc⟩ := room_count (D := 0) 1 2 (by decide : 0 < 1)
    (by decide) (by decide : 189 = capacity 1 2 1)
    (by decide : 2*14-1 = length 1 2) y hp
  exact ⟨A,hA,by omega⟩

end Regression.Ternary

namespace Regression.Attach
open DSA.Hardness

/-- Two ranks of role 1 grow at successive events and shrink in
reverse order. The intervening loads must be visible to the peak test. -/
def changes : Calendar 2 where
  last := 2
  span n := if n = 0 then 1 else 2
  replace n a := decide (n = 0 ∨ a = 1)
  delay n _ x := if n = 0 then 0 else if n = 1 then x.val else 1-x.val
  height n _ _ := if n = 1 then 2 else 1
  duration n := by split <;> decide
  initial a := by simp
  instant := rfl
  early n a x := by split_ifs <;> omega
  pos n a x := by split <;> decide

def first := Prefix.build 1 0 1 (by decide)
def joined := first.P.splice changes.tape
#guard Fintype.card changes.Job == 12
#guard (List.range 5).map (fun t => changes.tape.input.load t) == [8,9,10,9,8]
#guard (List.range 5).all (fun t => (changes.tape.input.live t).card == 8)
#guard changes.tape.input.peak == 10
#guard first.P.blueLoad == 7
#guard joined.T == 10
#guard joined.input.peak == 21
#guard (List.range 7).map (fun t => joined.input.load (t+5 : ℕ)) == [21,15,16,17,16,15,0]
#guard (Tests.program (m := 2) (q := 2) (fun _ x => x) (fun _ x => x) 1).length == 60

end Regression.Attach

namespace Regression
open DSA.Hardness.Triples

private theorem opposing_unsat : ¬∃ a, opposing.Satisfies a := by
  rintro ⟨a,h⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  change a 0 = true at hi
  change a 0 = false at hj
  rw [hi] at hj
  contradiction

/-- The actual strip and its constant-load variant both reject the
contradictory input, even with arbitrary real bottoms. -/
example (hp : 0 < 2) :
    ¬ (Basic.output opposing hp).input.Feasible (Basic.peak 2) ∧
    ¬ (Basic.filled opposing hp).input.Feasible (Basic.peak 2) := by
  have h := (Basic.feasible_iff (F := opposing) hp).not.mpr opposing_unsat
  exact ⟨h,fun f => h (((Basic.constant_load opposing hp).2.2.1 _).mp f)⟩

example (hp : 0 < 2) : ¬ (Rounds.output opposing hp).RoundUFP 42 24 :=
  (Rounds.ufp_iff (F := opposing) hp).not.mpr opposing_unsat

def positiveClause : Formula 1 1 where
  var _ := 0
  want _ := true

example (hp : 0 < 1) : ∃ y, (Basic.output positiveClause hp).Packed y (Basic.peak 1) :=
  Basic.yes hp (a := fun _ => true) (fun _ => ⟨0,rfl⟩)

#guard Basic.peak 1 == 408240
#guard Basic.peak 2 == 1428840

example (hp : 0 < 2) : ¬ (TwoRounds.output opposing hp).RoundUFP 42 14 :=
  (TwoRounds.ufp_iff (F := opposing) hp).not.mpr opposing_unsat

example (hp : 0 < 1) : (TwoRounds.output positiveClause hp).RoundSAP 21 14 :=
  (TwoRounds.sap_iff hp).mpr ⟨fun _ => true,fun _ => ⟨0,rfl⟩⟩

example : DSA.Hardness.Joining.PairGain 126 3 :=
  DSA.Hardness.Joining.Family.result (m := 5) (ℓ := 2) (z := 1)
    ⟨by decide,by decide,by decide,by decide⟩

#guard ThreePadding.peak 1 == 1024
#guard ThreePadding.peak 2 == 1600

example (hp : 0 < 1) : ∃ y, (ThreePadding.output positiveClause hp).Packed y (ThreePadding.peak 1) :=
  ThreePadding.yes (F := positiveClause) hp (a := fun _ => true) (fun _ => ⟨0,rfl⟩)

example : DSA.Hardness.Grid.Scale 40 2 6 := ⟨by decide,by decide,by decide⟩
example : DSA.Hardness.Grid.Scale 252 3 8 := ⟨by decide,by decide,by decide⟩

#guard ThreePadding.sixPeak 1 == 1536
#guard ClauseInput.clauses [] == 1
#guard ClauseInput.clauses [[]] == 2
#guard ClauseInput.nvars [[(999999999,true)],[(999999999,false)]] == 2

-- Both occurrences use the same index, even with sparse variable names.
#guard let f := ClauseInput.formula [[(999999999,true)],[(999999999,false)]]
       (f.var (⟨0,by decide⟩,0)).val == (f.var (⟨1,by decide⟩,0)).val

#guard ArityPadding.side 1 18 == 7
#guard ArityPadding.side 1 19 == 9
#guard ArityPadding.rows 1 18 == 392
#guard ArityPadding.rows 1 19 == 810

example : ∃ y, (ArityPadding.output 1 positiveClause).Packed y (ArityPadding.peak 1 1) :=
  ArityPadding.yes 1 (F := positiveClause) (a := fun _ => true) (fun _ => ⟨0,rfl⟩)

end Regression

namespace Regression.Binary
open DSA.Hardness.Wire

-- Equal lifetimes and equal heights still have separate coordinates.
private def repeatedJobs : Query := (2,4,[(0,1,2),(0,1,2)])

#guard valueTest repeatedJobs (12,2)
#guard !valueTest repeatedJobs (13,2)
#guard placementTest repeatedJobs [(0,1),(8,2)]
#guard !placementTest repeatedJobs [(0,1),(9,2)]

end Regression.Binary

namespace Regression.Gap
open DSA.Hardness.Wire

#guard fill 2 2 [(0,1,1),(1,2,2)] == [(0,1,1),(1,2,2),(0,1,1)]
#guard Round.capacity true == 14
#guard Round.capacity false == 24
#guard Round.countTest (2,4,[]) 6
#guard !Round.countTest (2,4,[]) 7

end Regression.Gap

namespace Regression.Advice
open DSA.Hardness.Wire

#guard colors 2 [(2,4,1),(0,3,1),(4,5,1)] == [1,0,0]
#guard colors 1 [(1,2,1),(0,1,1)] == [0,0]
#guard colors 0 [] == []
#guard pieces 2 [(1,3,2),(0,2,3)] == [(1,3,1),(1,3,1),(0,2,3)]
#guard halves 3 [(0,2,3),(0,1,4)] == [(0,2,3),(0,2,3),(0,1,8)]
#guard filledBottoms 3 2 [((0,2,1),1),((0,1,1),0)] == [1,0,2,0,2]

end Regression.Advice

namespace Regression.LowerBounds
open DSA.Hardness.Wire

#guard GridProgram.extend false 2 2 [(0,1,1),(1,2,2)] == [(0,1,1),(1,2,2)]
#guard GridProgram.extend true 2 2 [(0,1,1),(1,2,2)] == [(0,1,1),(1,2,2),(0,1,1)]

example : ∃ C G q : ℕ, Common C ∧ (∀ full, Transfer.Conclusions (GridProgram.Separates full) G) ∧
    (∀ two contiguous, Transfer.Conclusions
      (Round.Decision two contiguous (Round.gamma DSA.Hardness.Triples.ClauseInput.beta)) C) ∧
    Sharp q ∧ Decisions q := lower_bounds

end Regression.LowerBounds

namespace Regression.GapExtensions
open DSA.Hardness.Wire

#guard PeakProblem.addUnits (2,2,[(0,1,2)]) == (2,2,[(0,1,2),(1,2,1),(1,2,1)])
#guard QueueSearch.ok (1,2,[(0,1,2)]) (Batch.Code.resultCode (0,[2]))
#guard !(QueueSearch.ok (1,2,[(0,1,2)]) (Batch.Code.resultCode (0,[5/2])))

example : ∃ q, Randomized.Sharp q ∧ Randomized.Decisions q := Randomized.sharp_of_sat
example : ∃ c : ℝ, 0 < c ∧ ∀ full, GridProgram.RootHard full c := GridProgram.root_hard

end Regression.GapExtensions
