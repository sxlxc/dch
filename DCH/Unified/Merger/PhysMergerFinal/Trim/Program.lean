module
public import DCH.Unified.Merger.PhysMergerFinal.Payload
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkSite
import Mathlib.Tactic

/-! Trim one already-open stationary splitter at a directed contact.
The queue header address is in high register zero. Register six carries
the near endpoint of the contact edge. The walk deletes that endpoint
and all earlier entries in the direction of traversal. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine Fusion
open FingerTree24Mut (Step)
open scoped Classical

def prepare : Step R_tp 10 := .seqList [
  .copy (high 0) (port 0), .copy (high 7) (high 16), .copy (high 8) (high 17),
  .copy (high 6) (high 7), .read (high 0) 9 (high 8),
  .clear (port 1), .write (high 0) 9 (port 1)]

def restore : Step R_tp 10 :=
  .seq (.copy (high 16) (high 7)) (.copy (high 17) (high 8))

def program (back : Bool) : Machine :=
  .seq (port 27) (prepare.toRoutine (port 27))
    (.seq (port 27) (walkSiteRoutine back) (restore.toRoutine (port 27)))

def Keep (s t : State) := ∀ j, j ≠ laneReg 16 → j ≠ laneReg 17 → saved t j = saved s j

variable {s t u : State} {z : SiteData} {p q l r w : Word}

def staged (s : State) (z : SiteData) (p q l r w : Word) : State :=
  let a := ((s.put (port 0) (.ptr z.addr)).put (high 16) (bankRegs s 7)).put
    (high 17) (bankRegs s 8)
  let b := ((a.put (high 7) (bankRegs s 6)).put (high 8) w).put (port 1) .nil
  ⟨b.reg,s.heap.insert z.addr (siteRow z p q l r)⟩

theorem prepare_runs (cur : bankRegs s 0 = .ptr z.addr)
    (header : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    let a := staged s z p q l r w
    (prepare.toRoutine (port 27)).Runs s a 13 s.size ∧
      (low a).reg 0 = .ptr z.addr ∧ saved a anchor = .ptr z.addr ∧
      saved a (arg 7) = bankRegs s 6 ∧ saved a (arg 8) = w := by
  intro a
  have row : Function.update (siteRow z p q l r w) 9 .nil = siteRow z p q l r := by
    funext i; fin_cases i <;> rfl
  change s.reg (slot (laneReg 0)) = _ at cur
  refine ⟨(Step.sound _ _ ?_).1,?_,?_,?_,?_⟩
  · simp (disch := first | apply slots_ne;decide | exact apart _ _ | exact (apart _ _).symm)
      [prepare,Step.seqList,Step.exec,a,staged,high,bankRegs,reg_saved,Store.put,cur,header,row]
    rfl
  · change a.reg (port 0) = _
    simp (disch := first | exact Fusion.separate _ _ | apply Fusion.ports;decide)
      [a,staged,high,Store.put]
  · change a.reg (slot (laneReg 0)) = _
    simp (disch := first | apply slots_ne;decide | exact apart _ _)
      [a,staged,high,Store.put,cur]
  · change a.reg (slot (laneReg 7)) = _
    simp (disch := first | apply slots_ne;decide | exact apart _ _)
      [a,staged,high,Store.put]
  change a.reg (slot (laneReg 8)) = _
  simp (disch := exact apart _ _) [a,staged,high,Store.put]

theorem restore_runs (bank : saved u = saved (staged s z p q l r w))
    (cur : (low u).reg 0 = .ptr z.addr) :
    ∃ t, (restore.toRoutine (port 27)).Runs u t 3 u.size ∧ t.heap = u.heap ∧
      t.reg (port 0) = .ptr z.addr ∧ Keep s t := by
  let t := (u.put (high 7) (bankRegs u 16)).put (high 8) (bankRegs u 17)
  refine ⟨t,(Step.sound _ _ ?_).1,rfl,?_,?_⟩
  · simp (disch := apply slots_ne;decide) [restore,Step.exec,high,Store.put,t,bankRegs,reg_saved]
  · change u.reg (port 0) = _ at cur
    simp (disch := exact (apart _ _).symm) [t,Store.put,high,cur]
  intro j ne16 ne17
  have same (k) : u.reg (slot k) = (staged s z p q l r w).reg (slot k) := congrFun bank k
  have diff {k i : Fin R_core} (ne : k ≠ i) : slot k ≠ slot i :=
    slots_ne (fun e => ne (Fin.ext e))
  by_cases e : j = laneReg 8
  · subst j
    simp (disch := first | apply slots_ne;decide | exact apart _ _)
      [t,reg_saved,high,bankRegs,Store.put,same,staged]
  by_cases d : j = laneReg 7
  · subst j
    simp (disch := first | apply slots_ne;decide | exact apart _ _)
      [t,reg_saved,high,bankRegs,Store.put,same,staged]
  simp (disch := first | exact apart _ _ | apply diff;assumption)
    [t,reg_saved,high,Store.put,same,staged]

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
