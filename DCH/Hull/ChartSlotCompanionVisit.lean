module

public import DCH.Hull.ChartSlotCompanionReopened
import Mathlib.Tactic

/-! A charged physical second deletion, including the next density test and either branch of the user's continuation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}

local notation "raw_" => native s_ heap

open Lift.Companion (launch launch_runs finish finish_runs Open)
open Paper.Refresh (Decision LowerTree checkedFirst throughReport)
variable {e t : Lift.Companion.Packed 16} {back : Rows 6} {n : ExtractorMove.Mem}
  {used : ℕ} {next : ℕ → ℕ}

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
open ForkPath
open Merger (LocatorTable CallResult)
variable {q}


local notation "visitCredit" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "visitRate" => (Uniform.rate meter+412+437+2114)

abbrev report_ (b : Tree) (p : Point) := newlyVisible b.store (b.store.erase p)

/-- The native run retains the exact state just before the gate, to support
the recursive branch without rerunning the deletion or predicate. -/
structure Visit (d : JoinDelete.Physical.Directory) (live : Point → Bool)
    (step : PhysicalStep Paper.Cache) (root leaf child : ℕ) (outer : List Cell)
    (n : ExtractorMove.Mem) (b : Tree) (p : Point) (take : Bool) (E : Routine 16 9) where
  sib : Node Paper.Cache
  xs : List Point
  cm : Paper.Cache
  tab : LocatorTable
  shape : b.tree=.fork sib (.leaf xs) cm tab
  dest : ExtractorMove.Mem
  final_ : Tree
  ticks : ℕ
  dir : ℕ
  ans : CallResult Paper.Cache
  after_ : LocatorTable
  v : Cell
  through : (throughReport take E).Runs (n.put 0 (.ptr (d.base p))) dest ticks
    ((n.put 0 (.ptr (d.base p))).size+4*b.store.card)
  erased : final_.store=b.store.erase p
  parent : dest.reg 12=.ptr root
  addr : v∈outer
  point : v.point=p
  slot : dest.reg 2=.ptr v.addr
  output : take=true → Packet d dest.heap (report_ b p) (dest.reg 0)
  counts : Counts dest.heap root child leaf sib.store (xs.toFinset.erase p)
  cache : Paired d dir dest.heap ans.state (inputsAt true (xs.toFinset.erase p) sib.store) after_
  edit : ∃u w : ExtractorMove.Local,
    Response Borrowed.Compact.Zig.algorithm d dir u w cm (inputsAt true xs.toFinset sib.store)
      tab true p [] ans after_
  ordered : ans.output=(report_ b p).map after_.locate
  keep : ∀(R : Routine 16 9) (f : Form),¬ needsExtraction sib.store (xs.toFinset.erase p) →
    (checkedFirst take E R).Runs (n.put 0 (.ptr (d.base p)))
      (loaded dest child leaf sib.store (xs.toFinset.erase p)) (ticks+21)
      ((n.put 0 (.ptr (d.base p))).size+4*b.store.card) ∧
    CheckedRun publicOps live (.branch true f .leaf) step (CheckedRun.atForm publicOps live .leaf)
      b p final_ (report_ b p)
  more : ∀(R : Routine 16 9) (y : ExtractorMove.Mem) (time space : ℕ),
    needsExtraction sib.store (xs.toFinset.erase p) →
    R.Runs (loaded dest child leaf sib.store (xs.toFinset.erase p)) y time space →
      (checkedFirst take E R).Runs (n.put 0 (.ptr (d.base p))) y (ticks+21+time)
        (max ((n.put 0 (.ptr (d.base p))).size+4*b.store.card) space)
  fee : ticks+21+visitCredit ans.state≤visitCredit cm+visitRate*(1+(newlyVisible b.store (b.store.erase p)).length)

variable {take : Bool} {E : Routine 16 9}

theorem to_visit {sib : Node Paper.Cache} {xs : List Point} {cm : Paper.Cache}
    {tab : LocatorTable} (shape : b.tree=.fork sib (.leaf xs) cm tab)
    (check : Decision d live step root leaf child X (n.put 0 (.ptr (d.base p))) b sib xs cm tab p take E) :
    Nonempty (Visit d live step root leaf child X n b p take E) := by
  obtain ⟨dest,z,ticks,dir,ans,next_,pre,post,v,k,run,removed,counts,parent,
    split,point,_,_,addr,out,_,paired,edit,ordered,_,hold,more,fee⟩ := check
  have old : v∈X := by rw [split];simp
  exact ⟨sib,xs,cm,tab,shape,dest,z,ticks,dir,ans,next_,v,run,removed,parent,old,point,
    addr,fun yes => (out yes).1,counts,paired,edit,ordered,hold,more,fee⟩

theorem Reopened.visit
    (call : q.Reopened rep pivot send ps step a cache table f n b e back frame J next used s_ heap)
    (recurse : q.Recurse rep raw_ pivot send ps Q step live budget)
    (below : ∀k z,q.Framed rep raw_ pivot send ps k z → LowerTree d live root leaf k z.store)
    (hit : p∈UpperChain b.store) (living : ∀x∈report_ b p,live x=true)
    (take : Bool) (E : Routine 16 9) :
    Nonempty (Visit d live step root leaf child q.fork.upper n b p take E) := by
  obtain ⟨sib,xs,cm,tab,shape,check⟩ := q.revisit call.entered recurse call.native below
  exact to_visit shape (check p hit living take E)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
