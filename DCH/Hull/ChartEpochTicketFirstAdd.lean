module

public import DCH.Hull.ChartEpochTicketSeedPrice
import Mathlib.Tactic

/-! Execute the first complete insertion at a fresh level from the caller's registers to a queryable chart. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}


theorem seed_isolated {keep : BlockImage j → Prop}
    (cmds : Buffered bank a emptyIndex cs ⟨s.extra,h⟩ c f {} keep)
    (blank : c.pages=∅) (root : c.root=.nil) (sideNil : s.extra (operand 105 2)=.nil) :
    ∃B fb,Isolated a emptyIndex cs s h c f B fb keep := by
  obtain ⟨B,row,_,cut,_,reg,queue⟩ := cmds.data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lay,_,_,_,fixed,_⟩ := reg.queue
  have valid := (lay.names.saved _ (fixed.cut row cut)).2
  have initial := first_index reg.forget valid blank root
  rw [←sideNil] at initial
  exact ⟨B,row,isolateRows reg cut queue initial rfl (by simp [initialRows])⟩

def initialAdd := Routine.seq (port 0) (handoff wires.add bank.insert) establish

def initialPrice (j front publishTime : ℕ) :=
  (Epoch.Registry.rate+2169)*(j+1)+80075*front+1592+
    Buckets.Stream.cost navTime j 1 1 0+plantRate keyTime navTime*publishTime

/- The first insertion, including all queue construction and traversal.
The arbitrary caller heap is disjoint from the stored chart on return. -/
set_option maxRecDepth 4096 in
theorem Cold.add_with (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    {src₀ dst₀ : Shape j} (room fresh)
    (empty : ∀d db m H,src₀ d db m H)
    (carry : Carries (startState hs j) p big room fresh src₀ dst₀) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      ∃t k d g n B,initialAdd.Runs s t n (s.size+initialSpace j front clock) ∧
        t.heap=k ∪ s.heap ∧ k.Disjoint s.heap ∧
        Marked b t k d g B dst₀ ∧
        t.extra machine.cursor=.nil ∧ t.extra (operand 105 1)=d.root ∧
        Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
        Editable d k g b.data.idx (t.extra (operand 105 2)) B 2 ∧
        b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
        d.space k g≤7*initialSpace j front clock ∧
        n+d.potential g b.data.idx ≤ initialPrice j front clock := by
  let a := startState hs j
  obtain ⟨r,h,c,_,begin_,heap,dis,old,cmds,_,blank,nil_,sideNil,size,zero⟩ :=
    cold.begin_with hs p big arg room fresh empty carry
  let b := (a.add p big room fresh).ret
  have journal := seed_journal hs p big room fresh
  rw [journal] at old cmds
  obtain ⟨_,_,isolated⟩ := seed_isolated cmds blank nil_ sideNil
  have final : b.data.idx=(one b emptyIndex (.publish [] [singletonReport p])).ret.data := by
    have id := (add_exact a p big room fresh).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have history := add_entry (pre:=[]) (ids:=[]) (rs:=[singletonReport p]) (tail:=[]) a p big room fresh journal
  have ok := old.seed_legal history
  have names := old.registry.naming
  have pair : b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) := by
    rw [final,←JournalAdapter.project b names.2.1 names.1 names.2.2,
      ←Buckets.Stream.actual_eq,Buckets.Payload.tree,Buckets.First.inserted_eq rfl ok]
  have enough : 2*[singletonReport p].length≤2*degree j :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
  have capacity := seed_space old blank size
  obtain ⟨t,k,d,post,g,n,B,run,out,apart,active,stored,stop,root,layer_,edit,_,space,level,ready,paid⟩ :=
    isolated.bootstrap_with heap dis big rfl blank ok enough final
  rw [seed_allowance ready,level,zero] at paid
  have full := Routine.seq_runs (port 0) begin_ run
  refine ⟨t,k,d,g,_,B,full.mono le_rfl ?_,out,apart,⟨stored,active.root,active.index⟩,stop,root,layer_,edit,pair,
    space.trans (Nat.mul_le_mul_left _ capacity),?_⟩
  · change max (s.size+_+38) (_+s.size)≤_
    unfold initialSpace at *
    omega
  · unfold initialPrice
    omega

set_option maxRecDepth 4096 in
theorem Cold.add (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p) :
    let a := startState hs j
    ∃room fresh,
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      ∃t k d g n B,initialAdd.Runs s t n (s.size+initialSpace j front clock) ∧
        t.heap=k ∪ s.heap ∧ k.Disjoint s.heap ∧
        Serving b t k d g B ∧
        t.extra machine.cursor=.nil ∧ t.extra (operand 105 1)=d.root ∧
        Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
        Editable d k g b.data.idx (t.extra (operand 105 2)) B 2 ∧
        b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
        d.space k g≤7*initialSpace j front clock ∧
        n+d.potential g b.data.idx ≤ initialPrice j front clock :=
  by
  let a := startState hs j
  have room : a.data.count+1≤2^(j+1) := Nat.one_le_pow _ _ (by decide)
  have fresh : p∉a.data.live := Finset.notMem_empty _
  obtain ⟨t,k,d,g,n,B,go,heap,sep,active,tail⟩ :=
    cold.add_with hs p big arg room fresh (fun _ _ _ _ => trivial) (carries_any a p big room fresh)
  exact ⟨room,fresh,t,k,d,g,n,B,go,heap,sep,active.serving,tail⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
