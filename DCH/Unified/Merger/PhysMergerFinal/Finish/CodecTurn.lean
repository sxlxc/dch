module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMask
import Mathlib.Tactic

/-! Packing writes scalar one only at a deeply hidden location. Unpacking
propagates the previous canonical mark into just those locations. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

def readRight : Micro := .ifEq 3 6 (.clear 8) (.read 3 7 8)

def pack : Micro := .ifEq 4 6 .skip (.ifEq 5 4 (.ifEq 8 4 (.write 2 7 7) .skip) .skip)
def expand : Micro := .ifEq 4 7 (.seq (.write 2 7 5) (.copy 5 4)) .skip

def turn (enc : Bool) : Micro := .seqList [
  .read 2 1 3,.read 2 7 4,if enc then .seq readRight pack else expand,.copy 4 5,.copy 3 2]

def Ready (s : Mem) := s.reg 6 = .nil ∧ s.reg 7 = .scalar 1

def Starts (s : Mem) (pre tail : List Loc) :=
  s.reg 2 = front (tail.map Loc.addr) ∧ s.reg 5 = before pre ∧ Ready s

def Into (s t : Mem) := t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9

def loaded (s : Mem) (next mark : Word) := (s.put 3 next).put 4 mark

def decideStep (s : Mem) (enc : Bool) := (if enc then Step.seq readRight pack else expand).exec s

variable {t : Mem}

theorem turn_exec (pos : s.reg 2 = .ptr v.addr) (rd : s.heap.lookup v.addr = some row)
    (n : row 1 = front (tail.map Loc.addr)) {mark : Word} (m : row 7 = mark)
    (e : decideStep (loaded s (front (tail.map Loc.addr)) mark) enc = some t) :
    (turn enc).exec s = some ((t.put 5 (t.reg 4)).put 2 (t.reg 3)) := by
  rw [turn,Step.seqList,Step.exec]
  have one : (Step.read 2 1 3).exec s = some (s.put 3 (front (tail.map Loc.addr))) :=
    by simp [Step.exec,pos,rd,n]
  rw [one,Option.bind_some,Step.seqList,Step.exec]
  have two : (Step.read 2 7 4).exec (s.put 3 (front (tail.map Loc.addr))) =
      some (loaded s (front (tail.map Loc.addr)) mark) :=
    by simp +decide [Step.exec,pos,rd,m,loaded,Store.put]
  unfold decideStep at e
  rw [two,Option.bind_some,Step.seqList,Step.exec,e,Option.bind_some]
  simp +decide [Step.seqList,Step.exec,Store.put]
  all_goals simp

theorem pack_exec (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Progress x true (v::(tail++ys)) h s.heap)
    (start : Starts s pre (v::tail))
    (rd : h.lookup v.addr = some row) :
    let next := front (tail.map Loc.addr)
    let t := (loaded s next (optPtr v.shortcut)).put 8 (after tail)
    decideStep (loaded s next (optPtr v.shortcut)) true = some
      (if Deep x v.addr then {t with heap := s.heap.insert v.addr (Function.update row 7 (.scalar 1))}
       else t) := by
  let next := front (tail.map Loc.addr)
  let t := loaded s next (optPtr v.shortcut)
  have first : readRight.exec t = some (t.put 8 (after tail)) := by
    rcases next_tag a lane mask with ⟨eq,e⟩|⟨i,q,eq,lk,w⟩
    · simp +decide [readRight,t,loaded,Store.put,next,Step.exec,start.2.2.1,eq,e]
    simp +decide [readRight,t,loaded,Store.put,next,Step.exec,start.2.2.1,eq,lk,w]
  have ptr : s.reg 2 = .ptr v.addr := start.1
  have lk := at_cursor mask rd
  change (Step.seq readRight pack).exec t = _
  rw [Step.exec,first,Option.bind_some,a.deep_iff lane]
  by_cases center : optPtr v.shortcut = .nil
  · simp +decide [pack,t,next,loaded,Store.put,Step.exec,start.2.2.1,center]
  by_cases left : before pre = optPtr v.shortcut
  · by_cases right : after tail = optPtr v.shortcut <;>
      simp +decide [pack,t,next,loaded,Store.put,Step.exec,start.2.1,start.2.2.1,start.2.2.2,
        left,center,right,ptr,lk]
  simp +decide [pack,t,next,loaded,Store.put,Step.exec,start.2.1,start.2.2.1,left,center]

theorem expand_exec (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Progress x false (v::(tail++ys)) h s.heap)
    (start : Starts s pre (v::tail))
    (rd : h.lookup v.addr = some row) (key : row 7 = optPtr v.shortcut) :
    let next := front (tail.map Loc.addr)
    let t := loaded s next (optPtr v.shortcut)
    let mark := compress (Masked x false (v::(tail++ys))) v.addr row 7
    decideStep (loaded s next mark) false = some
      (if Deep x v.addr then {t with heap := s.heap.insert v.addr row} else t) := by
  have ptr : s.reg 2 = .ptr v.addr := start.1
  have lk := mask.read rd
  by_cases hit : Deep x v.addr
  · have prev := a.previous lane hit
    simp +decide [decideStep,expand,loaded,Store.put,Step.exec,start.2.1,start.2.2.2,ptr,lk,
      compress,Masked,hit,prev,←key]
  simp +decide [decideStep,expand,loaded,Store.put,Step.exec,start.2.2.2,compress,Masked,hit,key,opt_one]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
