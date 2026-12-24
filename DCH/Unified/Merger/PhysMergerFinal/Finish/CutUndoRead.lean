module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoGate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Eraser
import Mathlib.Tactic

/-! Collect both optional cut routes and the site header into a register triple. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

theorem big (j : Fin 24) (k : Fin 3) : 8 ≤ (slot j k).val := by simp [slot];omega

theorem aside (j : Fin 24) (k : Fin 3) {a : Reg} (small : a.val < 8) :
    a ≠ slot j k := fun h => (not_lt.mpr (big j k)) (h ▸ small)

theorem apart (j : Fin 24) {k l : Fin 3} (ne : k ≠ l) :
    slot j k ≠ slot j l := by simp [slot,Fin.ext_iff] at *;exact ne

theorem different {j j' : Fin 24} (ne : j ≠ j') (k l : Fin 3) :
    slot j k ≠ slot j' l := by simp [slot,Fin.ext_iff] at *;omega

def route (z : SiteData) (high : Bool) :=
  (z.endAt high).line.bind Line.route

def Has (r : Regs) (j : Fin 24) (z : SiteData) :=
  r (slot j 0) = .ptr z.addr ∧ ∀ high, r (visits j high) = optPtr (route z high)

def Void (r : Regs) (j : Fin 24) := ∀ high, r (visits j high) = .nil

structure Taken (r : Regs) (is : List (Fin 24)) (zs : List SiteData) : Prop where
  source : ∀ j ∈ is, Void r j ∨ ∃ z ∈ zs, Has r j z
  covers : ∀ z ∈ zs, ∃ j ∈ is, Has r j z

def follow (a : Fin 10) (d : Reg) : Step 80 10 :=
  .seq (.read 1 a d) (.seq (.read d 2 d) (.ifEq d 0 .skip (.read d 4 d)))

def takeOne (j : Fin 24) : Step 80 10 :=
  .ifEq 1 0 (.seq (.clear (slot j 1)) (.clear (slot j 2)))
    (.seq (.copy 1 (slot j 0)) (.seq (follow 2 (slot j 1))
      (.seq (follow 3 (slot j 2)) (.read 1 9 1))))

variable {addr : ℕ} {bd : BoundRec} {row : Row} {q : Reg} {a' : Fin 10} {wrd : Word}
  {z' : SiteData} {zs : List SiteData}

theorem follow_exec (nil : m.reg 0 = .nil) (at_ : m.reg 1 = .ptr addr)
    (rd : m.heap.lookup addr = some row) (link : row a' = .ptr bd.addr)
    (read : m.heap.lookup bd.addr = some (boundRow bd))
    (lines : ∀ l ∈ bd.line, m.heap.lookup l.addr = some (lineRow l)) (neq : (0 : Reg) ≠ q) :
    (follow a' q).exec m = some (m.put q (optPtr (bd.line.bind Line.route))) := by
  cases eq : bd.line with
  | none =>
    simp [follow,Step.exec,at_,rd,link,Store.put,read,boundRow,eq,neq,nil,optPtr]
  | some l =>
    simp [follow,Step.exec,at_,rd,link,Store.put,read,boundRow,eq,neq,nil,lines l eq,lineRow,optPtr]

def Kept (r u : Regs) (j : Fin 24) :=
  ∀ k, k ≠ 1 → (∀ n, k ≠ slot j n) → u k = r k

def Ready (h : Heap) (zs : List SiteData) :=
  WindowQueue.Rows h zs ∧ ∀ z ∈ zs, ∀ high, ∀ l ∈ (z.endAt high).line,
    h.lookup l.addr = some (lineRow l)

theorem take_one (nil : m.reg 0 = .nil) (cur : m.reg 1 = .ptr z'.addr)
    (a : Ready m.heap (z' :: zs)) (j : Fin 24) :
    ∃ n, (takeOne j).exec m = some n ∧ n.heap = m.heap ∧ Kept m.reg n.reg j ∧
      n.reg 1 = front (zs.map SiteData.addr) ∧ Has n.reg j z' := by
  obtain ⟨⟨⟨_,_,rd,lo,hi⟩,_⟩,lines⟩ := a
  let t := m.put (slot j 0) (.ptr z'.addr)
  have one : (Step.copy 1 (slot j 0)).exec m = some t := by simp [Step.exec,cur,t]
  have small (k : Reg) (hk : k.val < 8) (n) : k ≠ slot j n := aside j n hk
  have tnil : t.reg 0 = .nil := (Function.update_of_ne (small 0 (by decide) _) ..).trans nil
  have tcur : t.reg 1 = .ptr z'.addr := (Function.update_of_ne (small 1 (by decide) _) ..).trans cur
  let u := t.put (slot j 1) (optPtr (route z' false))
  have west : (follow 2 (slot j 1)).exec t = some u :=
    follow_exec tnil tcur rd rfl lo (lines _ List.mem_cons_self false) (small 0 (by decide) _)
  have unil : u.reg 0 = .nil := by simp only [u,Store.put,Function.update_of_ne (small 0 (by decide) _),tnil]
  have ucur : u.reg 1 = .ptr z'.addr := by simp only [u,Store.put,Function.update_of_ne (small 1 (by decide) _),tcur]
  let v := u.put (slot j 2) (optPtr (route z' true))
  have east : (follow 3 (slot j 2)).exec u = some v :=
    follow_exec unil ucur rd rfl hi (lines _ List.mem_cons_self true) (small 0 (by decide) _)
  have vcur : v.reg 1 = .ptr z'.addr := by simp only [v,Store.put,Function.update_of_ne (small 1 (by decide) _),ucur]
  refine ⟨v.put 1 (front (zs.map SiteData.addr)),?_,rfl,?_,rfl,?_,?_⟩
  · rw [takeOne,Step.exec,ite_eq_right (by rw [cur,nil];intro h;contradiction),
      Step.exec,one,Option.bind_some,Step.exec,west,Option.bind_some,Step.exec,east,Option.bind_some]
    simp [Step.exec,vcur,show v.heap = m.heap from rfl,rd];rfl
  · intro k ne off
    simp [Store.put,v,u,t,ne,off]
  · simp [Store.put,v,u,t,(small 1 (by decide) _).symm,
      apart j (show 0 ≠ 2 by decide),apart j (show 0 ≠ 1 by decide)]
  intro high
  cases high <;> simp [visits,Store.put,v,u,t,(small 1 (by decide) _).symm,
    apart j (show 1 ≠ 2 by decide)]

theorem take_none (nil : m.reg 0 = .nil) (cur : m.reg 1 = .nil) (j : Fin 24) :
    ∃ n, (takeOne j).exec m = some n ∧ n.heap = m.heap ∧ Kept m.reg n.reg j ∧
      n.reg 1 = .nil ∧ Void n.reg j := by
  refine ⟨(m.put (slot j 1) .nil).put (slot j 2) .nil,?_,rfl,?_,?_,?_⟩
  · simp [takeOne,Step.exec,nil,cur]
  · intro k ne off;simp [Store.put,off]
  · simp [Store.put,aside j _ (show (1 : Reg).val < 8 by decide),cur]
  intro high
  cases high <;> simp [visits,Store.put,apart j (show 1 ≠ 2 by decide)]

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
