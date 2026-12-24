module
public import DCH.Unified.Merger.DisjointCoreFront.Probe
public import DCH.Unified.Merger.DisjointCoreFront.Worklist
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open PerturbCmp SymbolicApply

abbrev R_tp := Color.R + R_core

theorem core_le : R_core ≤ R_tp := Nat.le_add_left _ _

/- Unlike a splitter item, a locator carries its cache in field 2.
The symbolic predicate bank is disjoint from the first 32 registers. -/
namespace RayBit
open Color
private theorem apart (i : Fin 32) (j : Fin MarkRegs) : port i ≠ bank j := by
  intro h
  have e := congrArg Fin.val h
  change i.val = 32 + j.val at e
  omega

private theorem diff {i j : Fin 11} (h : i ≠ j) : bank (markReg i) ≠ bank (markReg j) := by
  intro e
  exact h (Fin.ext (by simpa [markReg] using congrArg Fin.val (bank.injective e)))

/-- The far endpoint is the first possible failing comparison on a
covering cut. The cursor itself always stays on the original lane. -/
def far (back : Bool) : Fin 10 := if back then 0 else 1

inductive Payload (h : Heap) (back : Bool) (r : TieBookWrapper.Row) (a : ℕ) : Prop
  | vertex (none : r 7 = .nil) (cache : r 2 = .ptr a)
  | masked (tag : r 7 = .scalar 1) (cache : r 2 = .ptr a)
  | shortcut {i : ℕ} {row : TieBookWrapper.Row} (owner : r 7 = .ptr i)
      (cut : h.lookup i = some row) (cache : row (far back) = .ptr a)

theorem Payload.mono {f h : Heap} {back : Bool} {r : TieBookWrapper.Row} {a : ℕ}
    (p : Payload f back r a) (inc : Seed.Contains f h) : Payload h back r a := by
  cases p with
  | vertex n c => exact .vertex n c
  | masked m c => exact .masked m c
  | shortcut o l c => exact .shortcut o (inc _ _ l) c

def prep (back : Bool) (c : Fin 32) : Step R 10 :=
  .seqList [.const 1 (bank oneReg),.read (port 1) 7 (bank patchCurReg),
    .ifEq (bank patchCurReg) (port 27) (.read (port 1) 2 (bank patchCurReg))
      (.ifEq (bank patchCurReg) (bank oneReg) (.read (port 1) 2 (bank patchCurReg))
        (.read (bank patchCurReg) (far back) (bank patchCurReg))),
    .copy (port c) (bank cand0Reg),
    .clear (bank winnerReg),.clear (bank nilReg)]

def bit (back : Bool) (c dst : Fin 32) : Routine R 10 :=
  .seq (port 0) ((prep back c).toRoutine (port 0)) <|
  .seq (port 0) (RegisterMap.program (testCandBody cand0Reg) bank) ((finish dst).toRoutine (port 0))

theorem bit_runs (s : State) (back : Bool) (c dst : Fin 32) {item cache : ℕ} {p : TaggedPoint}
    {sc : SymShortcut} (cur : s.reg (port 1) = .ptr item)
    (nil : s.reg (port 27) = .nil)
    (payload : ∃ r, s.heap.lookup item = some r ∧ Payload s.heap back r cache)
    (pt : TaggedPointRow s.heap cache p) (cand : Stored s c sc) :
    ∃ t, (bit back c dst).Runs s t (clock+4) s.size ∧ t.heap = s.heap ∧
      t.reg (port dst) = Splitter.bitWord (strictlyAbove p sc) ∧
      ∀ j, j ≠ dst → t.reg (port j) = s.reg (port j) := by
  obtain ⟨a,pr,nx,hc,hs⟩ := cand
  obtain ⟨r,rd,pay⟩ := payload
  let u := ((((s.put (bank oneReg) (.scalar 1)).put (bank patchCurReg) (.ptr cache)).put
    (bank cand0Reg) (.ptr a)).put (bank winnerReg) .nil).put (bank nilReg) .nil
  have apart1 : bank patchCurReg ≠ bank oneReg := diff (by decide : (0 : Fin 11) ≠ 7)
  have ev : (prep back c).exec s = some u := by
    cases pay with
    | vertex n a => simp [prep,Step.seqList,Step.exec,u,Store.put,cur,rd,n,a,apart,hc,nil]
    | masked n a => simp [prep,Step.seqList,Step.exec,u,Store.put,cur,rd,n,a,apart,hc,nil,apart1.symm]
    | shortcut o l a => simp [prep,Step.seqList,Step.exec,u,Store.put,cur,rd,o,l,a,apart,hc,nil,apart1.symm]
  have start : ((prep back c).toRoutine (port 0)).Runs s u 13 s.size := (Step.sound _ _ ev).1
  let v := RegisterMap.gather bank u
  have cp : v.reg cand0Reg = .ptr a := by
    simp [v,RegisterMap.gather,u,Store.put,cand0Reg,nilReg,oneReg,winnerReg,
      diff (by decide : (1 : Fin 11) ≠ 6),diff (by decide : (1 : Fin 11) ≠ 5)]
  have pp : v.reg patchCurReg = .ptr cache := by
    simp [v,RegisterMap.gather,u,Store.put,patchCurReg,cand0Reg,nilReg,oneReg,winnerReg,
      diff (by decide : (0 : Fin 11) ≠ 6),diff (by decide : (0 : Fin 11) ≠ 5),
      diff (by decide : (0 : Fin 11) ≠ 1)]
  have one : v.reg oneReg = .scalar 1 := by
    simp [v,RegisterMap.gather,u,Store.put,nilReg,oneReg,winnerReg,patchCurReg,cand0Reg,
      diff (by decide : (7 : Fin 11) ≠ 0),diff (by decide : (7 : Fin 11) ≠ 1),
      diff (by decide : (7 : Fin 11) ≠ 6),diff (by decide : (7 : Fin 11) ≠ 5)]
  have win : v.reg winnerReg = .nil := by
    simp [v,RegisterMap.gather,u,Store.put,nilReg,winnerReg,diff (by decide : (5 : Fin 11) ≠ 6)]
  have nil : v.reg nilReg = .nil := by simp [v,RegisterMap.gather,u,Store.put]
  obtain ⟨w,go,heap,out,keep⟩ := testCandBody_runs cand0Reg
    (by simp [cand0Reg,markReg]) (by simp [cand0Reg,markReg]) v a cache sc p cp pp one
    ⟨pr,nx,hs⟩ pt
  have call := RegisterMap.runs _ bank u.reg go
  unfold v at call
  rw [RegisterMap.store_gather] at call
  let z := RegisterMap.store bank u.reg w
  have zw : z.reg (bank winnerReg) = (if strictlyAbove p sc then .ptr a else .nil) := by
    simp [z,RegisterMap.store,out,win]
  have zn : z.reg (bank nilReg) = .nil := by
    simp only [z,RegisterMap.store,RegisterMap.inside]
    exact (keep 6 (by decide) (by decide) (by decide)).trans nil
  let t := z.put (port dst) (Splitter.bitWord (strictlyAbove p sc))
  have done_ : ((finish dst).toRoutine (port 0)).Runs z t 2 z.size := by
    refine (Step.sound _ _ ?_).1
    cases h : strictlyAbove p sc <;> simp [finish,Step.exec,t,zw,zn,h,Splitter.bitWord]
  have size : z.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) heap
  have size' : (RegisterMap.gather bank u).size = s.size := rfl
  refine ⟨t,(Routine.seq_runs (port 0) start (Routine.seq_runs (port 0) call done_)).mono
    (by unfold clock; omega) (by rw [size,size']; simp),heap,by simp [t,Store.put],?_⟩
  intro j hj
  have ne : port j ≠ port dst := by simpa [port] using hj
  simp only [t,Store.put,Function.update_of_ne ne,z,RegisterMap.store,
    RegisterMap.outside bank u.reg w.reg (fun i => (apart j i).symm)]
  simp [u,Store.put,apart]
end RayBit

end DCH.Unified.Merger.DisjointCoreTwoPhase
