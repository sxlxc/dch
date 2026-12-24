module

public import DCH.Hull.ChartEpochTicketAddLeaf
import Mathlib.Tactic

/-! A single insertion program inspects the saved root address before dispatch. Its two input coordinates are preserved by the test. -/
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

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)

def checkRoot : Comparison (9+(width+105)) := .equal (Epoch.slot (operand 105 1)) (port 0)

def add := Routine.seq (port 0) ((Assignment.clear (port (K:=width+105) 0)).routine 6)
  (Routine.branch checkRoot initialAdd nextAdd)

def zero (s : Work 105) := s.put (port 0) .nil

theorem zero_extra (s : Work 105) : (zero s).extra=s.extra := by
  funext i
  change (zero s).reg (Epoch.slot i)=_
  simp only [zero,Store.put,Function.update_of_ne (Epoch.slot_ne _ _)]
  rfl

theorem zero_arg (arg : Argument s p) : Argument (zero s) p := by
  change (zero s).reg (port 1)=_ ∧ (zero s).reg (port 2)=_
  simp only [zero,Store.put, Function.update_of_ne (show port (K:=width+105) 1≠port 0 by decide),
    Function.update_of_ne (show port (K:=width+105) 2≠port 0 by decide)]
  exact arg

theorem Serving.zeroed (old : Serving a s h c f A) : Serving a (Terminal.zero s) h c f A := by
  refine ⟨?_,?_,?_⟩ <;> rw [zero_extra]
  · exact old.active
  · exact old.root
  · exact old.index

theorem Cold.zeroed (old : Cold s j) : Cold (Terminal.zero s) j := by
  constructor
  · rw [zero_extra];exact old.level
  · rw [zero_extra];exact old.empty

theorem Cold.check (old : Cold s j) : checkRoot.target (zero s)=some true := by
  have test : s.reg (Epoch.slot (operand 105 1))=.nil :=
    old.empty _ (JournalAdapter.separated 1 (Fin.natAdd 39 (5 : Fin 66)))
  simp [checkRoot,Comparison.target,zero,Store.put,Function.update_of_ne (Epoch.slot_ne _ _),test]

theorem Serving.check (old : Serving a s h c f A) (paired : PairedRoot a.data.idx) :
    checkRoot.target (zero s)=some false := by
  obtain ⟨x,root,_⟩ := paired
  obtain ⟨_,_,arc,_⟩ := old.index.expand
  obtain ⟨_,dir,_⟩ := arc.index.routing.rows
  rw [root,Root.named,ChartIndex.Directory] at dir
  have test : s.reg (Epoch.slot (operand 105 1))=.ptr _ := old.root.trans dir.1
  simp [checkRoot,Comparison.target,zero,Store.put,Function.update_of_ne (Epoch.slot_ne _ _),test]

theorem add_branch {value : Bool} (test : checkRoot.target (zero s)=some value)
    (exec : (if value then initialAdd else nextAdd).Runs (zero s) t n cap) :
    add.Runs s t (n+3) cap := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs s (zero s) 1 s.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=s) rfl
  have run := Routine.branch_runs (P:=initialAdd) (Q:=nextAdd) test exec
  have bound : s.size≤cap := exec.input_size
  exact (Routine.seq_runs (port 0) clear run).mono (by omega) (max_le bound (max_le bound le_rfl))

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
