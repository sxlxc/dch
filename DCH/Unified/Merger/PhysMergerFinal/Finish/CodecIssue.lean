module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDivider
import Mathlib.Tactic

/-! Issue a one-crossing request directly from an owner and its two adjacent lane edges. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

def readOwner (g : Heap) (o : OwnerRec) :=
  ∃ q, g.lookup o.addr = some q ∧ q 2 = .ptr o.leftSrc.node ∧ q 3 = .ptr o.rightSrc.node

theorem owner_read {z : SiteData} (stock : ArchiveState x root g []) (mz : z ∈ x.both)
    (own : z.owner = some o) : readOwner g o := by
  obtain ⟨_,rd,_,fields⟩ := (stock.stock _ mz _ own).control
  exact ⟨_,rd,fields 2 (by decide),fields 3 (by decide)⟩

def dividerCell (o : OwnerRec) (l r : Loc) : Row :=
  ![.scalar 1,.ptr o.leftSrc.node,.ptr l.node,.ptr r.node,.ptr o.rightSrc.node,
    .nil,.nil,.nil,.nil,.nil]

def requestCell (o : OwnerRec) (i j : ℕ) : Row :=
  ![.ptr o.leftSrc.node,.ptr o.rightSrc.node,.ptr i,.ptr j,
    .nil,.nil,.nil,.nil,.ptr o.leftSrc.node,.ptr o.rightSrc.node]

def requests (o : OwnerRec) (l r : Loc) (i j : ℕ) : Event :=
  ⟨j,requestCell o i j,ask [] [] (fun _ _ => none) (fun _ _ => none) (divider o l r) i⟩

def issue : Micro := .seqList [
  .read 0 2 1,.read 0 3 4,.read 1 4 2,.read 4 3 3,.const 1 5,.clear 8,.clear 9,
  .alloc 6,.write 6 0 5,.write 6 1 1,.write 6 2 2,.write 6 3 3,.write 6 4 4,
  .alloc 0,.write 0 0 1,.write 0 1 4,.write 0 2 6,.write 0 3 0,.write 0 8 1,.write 0 9 4]

def askHeap (h : Heap) (o : OwnerRec) (l r : Loc) (i : ℕ) :=
  h.insert i (dividerCell o l r)

def queued (h : Heap) (o : OwnerRec) (l r : Loc) (i j : ℕ) :=
  (askHeap h o l r i).insert j (requestCell o i j)

theorem issue_runs (guard : Guard y g J G)
    (cur : Quartet y o l r) (owner : readOwner g o) (inc : Contains g m.heap)
    (head : m.reg 0 = .ptr o.addr) :
    ∃ n i j, (issue.toRoutine 8).Runs m n 39 (m.size+2) ∧
      n.heap = queued m.heap o l r i j ∧ i ∉ m.heap ∧ j ∉ askHeap m.heap o l r i ∧
      n.reg 0 = .ptr j ∧ n.reg 8 = .nil ∧ n.reg 9 = .nil := by
  obtain ⟨_,rd,left,right⟩ := owner
  obtain ⟨pre,tail,west⟩ := cur.left
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (guard.1 _) west
  obtain ⟨pre',tail',east⟩ := cur.right
  have eq : y.lane (!o.left.side) = (pre' ++ [r]) ++ o.rightSrc :: tail' := by simp [east]
  obtain ⟨_,_,_,_,lk'⟩ := TaggedLane.read (guard.1 _) eq
  have prev : TaggedLane.before (pre' ++ [r]) = .ptr r.node := by
    simp [TaggedLane.before,optPtr]
  have next' : TaggedLane.after (l::tail) = .ptr l.node := rfl
  let i := m.heap.keys.sup Nat.succ
  let j := (askHeap m.heap o l r i).keys.sup Nat.succ
  let z := (((((((m.put 1 (.ptr o.leftSrc.node)).put 4 (.ptr o.rightSrc.node)).put
    2 (.ptr l.node)).put 3 (.ptr r.node)).put 5 (.scalar 1)).put 8 .nil).put 9 .nil)
  let n : Mem := ⟨((z.put 6 (.ptr i)).put 0 (.ptr j)).reg,queued m.heap o l r i j⟩
  have first : Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 1)) 1 (.ptr o.leftSrc.node))
      2 (.ptr l.node)) 3 (.ptr r.node)) 4 (.ptr o.rightSrc.node) = dividerCell o l r := by
    funext k;fin_cases k <;> simp +decide [dividerCell]
  have last : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr o.leftSrc.node))
        1 (.ptr o.rightSrc.node)) 2 (.ptr i)) 3 (.ptr j)) 8 (.ptr o.leftSrc.node))
        9 (.ptr o.rightSrc.node) = requestCell o i j := by
    funext k;fin_cases k <;> simp +decide [requestCell]
  have ev : issue.exec m = some n := by
    have slot' : m.heap.keys.sup Nat.succ = i := rfl
    have slot'' : (m.heap.insert i (dividerCell o l r)).keys.sup Nat.succ = j := rfl
    simp +decide [issue,Step.seqList,Step.exec,Store.put,head,inc _ _ rd,left,right,inc _ _ lk,
      inc _ _ lk',searchRow,prev,next',first,last,slot',slot'',n,z,queued,askHeap]
  exact ⟨n,i,j,(Step.sound _ _ ev).1,rfl,FingerTree24Mut.fresh_notMem_heap _,
    FingerTree24Mut.fresh_notMem_heap _,rfl,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
