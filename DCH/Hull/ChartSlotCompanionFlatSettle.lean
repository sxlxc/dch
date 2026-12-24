module

public import DCH.Hull.ChartSlotCompanionFlatAnswer
import Mathlib.Tactic

/-! Fund the first and subsequent call together on the same forest. -/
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

def budget₂ (m : ℕ) := budget₁ m+(rate₀+2114)

theorem flat_report (canonical : vertexFinset b.store=b.store) (p : Point) : report_ b p=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨seen,hidden⟩ := List.mem_filter.mp hz
  have mem := Finset.mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp seen))
  exact of_decide_eq_true hidden (mem_upperChain.mpr
    (mem_vertexFinset.mp (by rw [canonical];exact mem)))

theorem ActiveCall.paid_two
    (issued : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used)
    (canonical : vertexFinset b.store=b.store)
    (V : Second issued.native p take) {spent : ℕ}
    (total : used+spent≤44*(effort (S∪T).card b+V.ticks)+9) :
    bill used spent+13244*credit₀ V.ans.state≤13244*budget₂ (S∪T).card+2814 ∧
      2*(1+used)+2*spent≤88*budget₂ (S∪T).card+20 := by
  have second := V.fee
  simp only [flat_report canonical,List.length_nil,Nat.add_zero,Nat.mul_one] at second
  have cost := issued.native.price
  unfold effort at total
  unfold bill budget₂ budget₁
  constructor <;> omega

def allowance₂ (S : Finset Point) (p : Point) (xs : List (Finset Point)) :=
  prepaid S xs+3203+13244*budget₂ (S.erase p).card

def capacity₂ (S : Finset Point) (p : Point) (xs : List (Finset Point)) :=
  space p S xs+22+88*budget₂ (S.erase p).card

def tailTime (used spent : ℕ) := 7*(27*spent+16*(used+spent)+8)

structure Settlement (p : Point) (original : Finset Point) (xs : List (Finset Point)) (work : ℕ)
    (issued : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used)
    (z : Point) (take : Bool) where
  V : Second issued.native z take
  t : Driver
  w : Rows 6
  M : Rows 9
  final : ℕ → ℕ
  spent : ℕ
  go : (later take).Runs (nextInput target d z) t (tailTime used spent) (target.size+2*spent)
  ready : Descent.Ready (local37 t) M final w frame
  held : Lift.Kept J back next M w final
  ports : Grove.Hands (local37 (nextInput target d z)) (local37 t)
  answer : Answer V heap t M
  time : fullTime work used+tailTime used spent+13244*credit₀ V.ans.state+
    7000*remaining p xs+13944*(Grove.packet original p).length≤allowance₂ original p xs
  peak : fullSpace p original xs used+2*spent≤capacity₂ original p xs

theorem ActiveCall.settle
    (issued : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used)
    (canonical : vertexFinset b.store=b.store)
    (pts : b.store=out.lines.erase p)
    (fee : work+7000*remaining p xs+13944*(delta).length≤prepaid out.lines xs+296)
    (z : Point) (hz : z∈UpperChain b.store) (take : Bool) :
    Nonempty (Settlement p out.lines xs work issued z take) := by
  obtain ⟨V⟩ := issued.native.second hz take
  obtain ⟨t,w,M,final,spent,go,ready,held,ports,answer,total⟩ := issued.resume canonical hz V
  have cost := issued.paid_two canonical V total
  rw [←issued.native.points,pts] at cost
  rcases cost with ⟨time,peak⟩
  refine ⟨V,t,w,M,final,spent,go,ready,held,ports,answer,?_,?_⟩
  · unfold fullTime tailTime allowance₂
    unfold bill at time
    omega
  unfold fullSpace capacity₂
  omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
