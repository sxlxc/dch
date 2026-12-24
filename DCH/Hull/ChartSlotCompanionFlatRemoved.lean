module

public import DCH.Hull.ChartSlotCompanionFlatSurvives
import Mathlib.Tactic

/-! Public deletion from the newly created chart using the original point directory. -/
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


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

open Grove.Upward (Shipment roundPacket reports prepaid)
open JoinDelete.ReplyPath (remaining)


variable {dst_ : Driver}

variable {obj : Bearing hs ranks d K out root}
  {deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root}

open Paper.Refresh (LowerTree)
open Lift.Companion (launch)
variable {target : Driver} {used : ℕ} {end_ : ExtractorMove.Mem}
local notation "halo" => native (fetch dst_) heap
local notation "delta" => Grove.packet out.lines p


namespace Flat

open Paper.Refresh (Promote.Leaf Promote.Stacks)
open Merger.Physical.SourceSplice (Chain.hasPayload build_chain chain_fields)
open Merger.Physical (Base)
variable {z : Cell} {f₀ : Fin 9}

variable {q}

variable (setup : Setup q m s) (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))

open Paper.Refresh

variable (count : Counted H l)

open Merger.Physical.SourceSplice (shell_same base_not_shell ptr)
variable (index : Grove.Prepare.Operand.Index.Indexed q)

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit₀" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "rate₀" => (Uniform.rate meter+412+437)
local notation "leafStep" => (CheckedRun.atForm publicOps (fun _ => true) Form.leaf)
variable {sib : Node Paper.Cache} {ys : List Point} {cm : Paper.Cache} {tab : Merger.LocatorTable}

variable {n_ : ExtractorMove.Mem}

open Lift.Companion (Open launch_runs finish finish_runs)

variable {area : Rows 6} {final : ℕ → ℕ}

open ForkPath
open Merger (LocatorTable CallResult)
variable {take : Bool}

variable {first : First q pivot ps cache table n_ b} {M : Rows 9}

variable {call : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used}

open Lift (translated window renamed_read)
open Grove.Prepare.Operand.Index (create_runs join_growing)
local notation "indexJoin" => Grove.Prepare.Operand.Index.join

open JoinDelete.Physical.JoinLevel (rootOf blank)
variable {j : ℕ}

variable {entry : Entry obj s_ heap}

variable {created : Created hs ranks d out cache table (fetch target) J back frame next used}

structure Removed
    (c : Created hs ranks d out cache table (fetch target) J back frame next used)
    (p : Point) (take : Bool) (sz : ℕ) where
  V : Second c.issue.native p take
  t : Driver
  w : Rows 6
  M : Rows 9
  final : ℕ → ℕ
  spent : ℕ
  go : (later take).Runs (nextInput target d p) t (tailTime used spent) (target.size+2*spent)
  ready : Descent.Ready (local37 t) M final w frame
  held : Lift.Kept J back next M w final
  ports : Grove.Hands (local37 (nextInput target d p)) (local37 t)
  answer : Answer V c.heap t M
  survivors : Survives d M c.root out.lines c.obj.pair.fork.upper V.v
  detached : Detached d M p V.v.addr
  packet : take=true → Packet d M (newlyVisible out.lines (out.lines.erase p)) (t.reg 2)
  time : useTime sz used+tailTime used spent+13244*credit₀ V.ans.state≤rates.time*sz
  peak : useSpace sz used+2*spent≤rates.space*sz

theorem Created.delete
    (c : Created hs ranks d out cache table (fetch target) J back frame next used)
    {sz : ℕ} (le : 1+(c.obj.left.lines∪c.obj.right.lines).card≤sz)
    (p : Point) (hp : p∈out.lines) (take : Bool) :
    Nonempty (Removed c p take sz) := by

  have hit : p∈UpperChain c.b.store := mem_upperChain.mpr
    (mem_vertexFinset.mp (by rw [c.canonical,c.points];exact hp))
  obtain ⟨V⟩ := c.issue.native.second hit take
  obtain ⟨t,w,M,final,spent,go,ready,held,ports,answer,total⟩ := c.issue.resume c.canonical hit V
  obtain ⟨time,peak⟩ := c.bill_two le V total
  have eq : nextInput target c.entry.private_ p=nextInput target d p := by
    rw [nextInput,nextInput,c.entry.fixed p hp]
  rw [eq] at go ports
  refine ⟨V,t,w,M,final,spent,go,ready,held,ports,answer,c.survives hp V answer,?_,?_,time,peak⟩
  · obtain ⟨⟨link,r,rd,x,y⟩,nil_⟩ := answer.detached
    rw [c.entry.fixed p hp] at link rd
    exact ⟨⟨link,r,rd,x,y⟩,nil_⟩
  intro yes
  rw [←c.points]
  obtain ⟨cs,hd,chain,points,_⟩ := (answer.output yes).contents
  refine ⟨cs,hd,chain,points,?_⟩
  rw [flat_report c.canonical p] at points
  have none := List.map_eq_nil_iff.mp points
  simp [none]

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
