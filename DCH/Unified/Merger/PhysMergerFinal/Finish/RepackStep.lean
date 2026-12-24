module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackTurn
import Mathlib.Tactic

/-! One local step advances the cursor and preserves the marker contract. -/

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

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack

def At (x : Data) (s : Mem) (pre rest : List Loc) (stop : Word) :=
  s.reg 2 = front (rest.map Loc.addr) ∧ s.reg 10 = stop ∧ follows x pre (s.reg 5) ∧ Ready s

theorem tick_runs (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Packed D h s.heap) (safe : sound x D) (start : At x s pre (v::tail) w) :
    ∃ t, (tick.toRoutine 6).Runs s t 24 s.size ∧
      Packed (stepMask x D v) h t.heap ∧ At x t (pre++[v]) tail w ∧ Into s t := by
  obtain ⟨row,rd,n,key⟩ := a.cell d pre v tail lane
  let ptr := front (tail.map Loc.addr)
  let mark := tag D v
  let stored := compress D v.addr row
  have pos : s.reg 2 = .ptr v.addr := start.1
  have lk : s.heap.lookup v.addr = some stored := mask.read rd
  have nj : stored 1 = ptr := (compress_other (by decide)).trans n
  have mj : stored 7 = mark := read_mark key
  obtain ⟨right,b,r⟩ := ahead a lane mask safe
  let t := loaded s ptr mark
  let u := t.put 8 right
  let z := act (Deep x v.addr) u v.addr stored
  have go : readRight.exec t = some u := by
    rcases r with ⟨e,rfl⟩|⟨_,q,e,read,eq⟩
    · simp +decide [readRight,t,u,loaded,Store.put,ptr,Step.exec,start.2.2.2.1,e]
    simp +decide [readRight,t,u,loaded,Store.put,ptr,Step.exec,start.2.2.2.1,e,read,eq]
  have done_ : check.exec u = some z := by
    have cur : u.reg 2 = .ptr v.addr := by simp +decide [u,t,loaded,Store.put,pos]
    have ready : Ready u := by
      simp +decide [Ready,u,t,loaded,Store.put,start.2.2.2.1,start.2.2.2.2]
    rw [choose cur (show u.heap.lookup v.addr = some stored from lk) ready]
    have guard : test (u.reg 5) (u.reg 4) (u.reg 8) = Deep x v.addr := by
      simpa +decide [u,t,loaded,Store.put,mark] using
        propext (correct a lane safe start.2.2.1 b)
    rw [guard]
  have body : tick.exec s = some ((z.put 5 (z.reg 4)).put 2 (z.reg 3)) := by
    rw [tick,Step.seqList,Step.exec]
    have one : (Step.read 2 1 3).exec s = some (s.put 3 ptr) :=
      by simp [Step.exec,pos,lk,nj]
    rw [one,Option.bind_some,Step.seqList,Step.exec]
    have two : (Step.read 2 7 4).exec (s.put 3 ptr) = some t := by
      simp +decide [Step.exec,pos,lk,mj,t,loaded,Store.put]
    rw [two,Option.bind_some,Step.seqList,Step.exec,Step.exec,go,Option.bind_some,done_,Option.bind_some]
    simp +decide [Step.seqList,Step.exec,Store.put]
    all_goals simp
  have bound : tick.cost ≤ 24 := by decide
  have room : tick.allocs = 0 := by decide
  have reg : z.reg = u.reg := by unfold z act;split <;> rfl
  refine ⟨_,(Step.sound _ 6 body).1.mono bound (by rw [room,Nat.add_zero]),
    advance (s:=u) mask rd safe,?_⟩
  simp +decide [At,Ready,Into,Store.put,reg,u,t,loaded,mark,ptr,start.2.1,
    start.2.2.2.1,start.2.2.2.2,next safe]

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
