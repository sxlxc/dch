module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecAnswer
import Mathlib.Tactic

/-! A complete bridge lookup with a fixed scratch bank, exact search cost and three temporary rows. -/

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

def Measured (h : Heap) (pool : Finset Point) (item : Event) :=
  ∃ phy base, Schedule.Valid base pool [] item ∧ Nonempty (Clipped phy item) ∧ Contains h phy

theorem Guard.resolve_runs (guard : Guard y g J G)
    (model : Forecast x y I J K G b false a lo hi pkt vs)
    (lay : HistoricalLayout x root I K u h)
    (mem : o ∈ DisjointCoreFront.owners x)
    (old : Quartet x o l r) (now : Quartet y o l r)
    (owner : readOwner g o) (inc : Contains g m.heap) (ptr : m.reg 0 = .ptr o.addr)
    {bank : Fin Queue.R → Word} (nil : bank Queue.null = .nil) :
    ∃ t item answer, resolve.Runs (m.extend bank) t (PhysMergerImpl.Phase.ticks answer + 315)
        (m.size + 3) ∧ t.heap = m.heap ∧ Answer y o l r t item answer ∧
      Measured m.heap J.points item := by
  obtain ⟨n,i,j,first,hp,free,free',top,zero,ls⟩ := issue_runs guard now owner inc ptr
  obtain ⟨qry,⟨div,_,⟨base,valid⟩,⟨cl⟩⟩,located⟩ := guard.request model lay mem old now inc free j
  let e := retarget (requests o l r i j) qry
  have slot : n.heap.lookup e.slot = some e.row := by rw [hp];exact Finmap.lookup_insert _
  have sub : Contains (askHeap m.heap o l r i) n.heap := by
    intro k q rd
    have ne : k ≠ j := fun eq => free' (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    rw [hp,queued,Finmap.lookup_insert_of_ne _ ne,rd]
  obtain ⟨v,b',z,r',go,out,issued,ok,ptr',_,_,_⟩ :=
    LocalSearch.hit (s:=n) valid cl sub free' slot top ls (by decide) zero bank nil
  rw [hp] at out
  obtain ⟨u,last,end_,left,right⟩ := conclude_runs (n:=v) (h:=m.heap)
    (o:=o) (l:=l) (r:=r) (i:=i) (j:=j) ptr' issued out free free'
  have run := (issue.toRoutine 8).bank_runs bank first
  have close := (conclude.toRoutine 8).bank_runs b' last
  have middle := Routine.seq_runs (entryPort 8) go close
  have full := Routine.seq_runs (entryPort 8) run middle
  have sz := first.output_size
  have near : v.size ≤ n.size + 1 := go.output_size
  refine ⟨_,e,r',full.mono (by omega) (by omega),end_,
    ⟨⟨rfl,rfl⟩,?_,located,?_,?_,?_⟩,_,_,valid,⟨cl⟩,?_⟩
  · exact div
  · obtain ⟨s,hit⟩ := ok
    exact ⟨s,(show z.query = e.query from congrArg Event.query issued) ▸ hit⟩
  · exact (Banks.left_reg u.reg b' u.heap 1).trans left
  · exact (Banks.left_reg u.reg b' u.heap 2).trans right
  intro k row rd
  have ne : k ≠ i := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  exact (Finmap.lookup_insert_of_ne _ ne).trans rd

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
