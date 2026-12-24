module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRequest
import Mathlib.Tactic

/-! Read both contact nodes and release the temporary slot and divider, restoring the exact input heap. -/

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

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

def conclude : Micro := .seqList [
  .read 0 0 1,.read 0 1 2,.read 0 2 3,.free 0,.free 3]

theorem erase_alloc {i} (off : i ∉ h) (row : Row) : (h.insert i row).erase i = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr off]
  rw [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]

theorem conclude_runs {z : Ticket} (ptr : n.reg 0 = .ptr j)
    (issued : unpack z = retarget (requests o l r i j) qry)
    (heap : n.heap = (queued h o l r i j).insert j (contact z answer))
    (free : i ∉ h) (free' : j ∉ askHeap h o l r i) :
    ∃ m, (conclude.toRoutine 8).Runs n m 9 n.size ∧ m.heap = h ∧
      m.reg 1 = .ptr (qry.a answer.final.left.atIndex) ∧
      m.reg 2 = .ptr (qry.b answer.final.right.atIndex) := by
  have rd : n.heap.lookup j = some (contact z answer) := by rw [heap,Finmap.lookup_insert]
  have each : (contact z answer) 0 = .ptr (qry.a answer.final.left.atIndex) ∧
      (contact z answer) 1 = .ptr (qry.b answer.final.right.atIndex) ∧
      (contact z answer) 2 = .ptr i := by
    have eq : z.query = qry := congrArg Event.query issued
    have row : z.old = requestCell o i j := congrArg Event.row issued
    simp +decide [contact,eq,row,requestCell]
  have first : n.heap.erase j = askHeap h o l r i := by
    rw [heap,queued,Finmap.insert_insert,erase_alloc free']
  have last : (n.heap.erase j).erase i = h := by rw [first,askHeap,erase_alloc free]
  have mem : j ∈ n.heap := Finmap.mem_of_lookup_eq_some rd
  have live : i ∈ n.heap.erase j := by rw [first,askHeap];simp
  let m : Mem := ⟨(((n.put 1 (.ptr (qry.a answer.final.left.atIndex))).put
    2 (.ptr (qry.b answer.final.right.atIndex))).put 3 (.ptr i)).reg,h⟩
  have ev : conclude.exec n = some m := by
    simp +decide [conclude,Step.seqList,Step.exec,Store.put,ptr,rd,each.1,each.2.1,each.2.2,
      mem,live,last,m]
  exact ⟨m,(Step.sound _ _ ev).1,rfl,rfl,rfl⟩

abbrev Device := Store (16+Queue.R) 10
abbrev entryPort (k : Fin 16) := Fin.castAdd Queue.R k

def resolve := Routine.seq (entryPort 8) ((issue.toRoutine 8).bank Queue.R)
  (.seq (entryPort 8) LocalSearch.event ((conclude.toRoutine 8).bank Queue.R))

structure Answer (y : Data) (o : OwnerRec) (l r : Loc) (t : Device)
    (item : Event) (answer : SearchResult) : Prop where
  starts : item.row 0 = .ptr o.leftSrc.node ∧ item.row 1 = .ptr o.rightSrc.node
  sep : item.query.z = divider o l r
  located : ∀ᶠ τ in levels, Located y item τ
  sound : ∃ s, PhysMergerImpl.Phase.Hit item.query s answer
  left : t.reg (entryPort 1) = .ptr (item.query.a answer.final.left.atIndex)
  right : t.reg (entryPort 2) = .ptr (item.query.b answer.final.right.atIndex)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
