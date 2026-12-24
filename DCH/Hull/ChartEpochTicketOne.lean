module

public import DCH.Hull.ChartEpochTicketCircuit
import Mathlib.Tactic

/-! Execute a singleton erase journal through the final failed loop test. The cost includes the initial flag and the branch back to the caller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {A : ArchiveRows}
variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

theorem Registered.stop {keep : BlockImage j → Prop} (ok : Registered Y a idx [] m c f A keep) : m.reg (Y.saved 19)=.nil := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,empty⟩ := ok.queue
  exact empty

set_option maxRecDepth 4096 in
theorem Registered.one_erase (S : Scratch Y) (publish : Routine (9+K) 6)
    (prior : Registered Y a idx [.erase l] ⟨s.extra,h⟩ c f A)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) :
    let G := S.driver publish
    let dest := idx.db.links.actual.owner l
    let next := (one a idx (.erase l)).ret.data
    ∃u k g n,G.program.Runs s u n (s.size+roomPeak f c.page dest) ∧
      u.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Registered Y a next [] ⟨u.extra,k⟩ c g A ∧
      c.space k g≤c.space h f ∧ n+c.assets g≤c.assets f+roomCost f c.page true dest+225 := by
  let G := S.driver publish
  obtain ⟨v,init_,start,priv,flag⟩ := G.flag_runs s
  have ready : Registered Y a idx [.erase l] ⟨v.extra,h⟩ c f A := by rw [priv];exact prior
  obtain ⟨i,row,t,k,g,n,ptr,rd,kind,go,_,heap,dis,_,left,_,space,paid⟩ :=
    ready.consume S (start.trans eq) apart flag rfl rfl
  have run := G.fetch_runs v ptr (by rw [start,eq,Finmap.lookup_union_left
    (Finmap.mem_of_lookup_eq_some rd)];exact rd)
  have branch := G.dispatch_runs flag kind go
  obtain ⟨u,tail,mem,regs,active⟩ := G.flag_runs t
  have body_ := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) branch tail)
  have stop := active.test
  have done : u.extra G.cursor=.nil := by rw [regs];exact left.stop
  simp only [done,ne_eq,not_true_eq_false,decide_false] at stop
  have yes := flag.test
  simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
  have loop := Routine.while_step (reg:=port 0) yes body_ (Routine.while_done stop)
  have full := Routine.seq_runs (port 0) init_ loop
  have size : v.size=s.size := congrArg (fun h => h.keys.card) start
  have back : u.size=t.size := congrArg (fun h => h.keys.card) mem
  have peak := go.output_size
  refine ⟨u,k,g,n+27,full.mono (by omega) ?_,mem.trans heap,dis,?_,space,by omega⟩
  · omega
  · rw [regs];exact left

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
