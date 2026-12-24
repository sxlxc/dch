module

public import DCH.Hull.ChartSlotCompanionFlatCreate
import Mathlib.Tactic

/-! Pay for both public calls by the two child hull lengths, including retained cache credit. -/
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

local notation "joinRate" => (13244*(30+(rate₀+2048)+(rate₀+2114))+5966)
local notation "joinSpace" => (88*(30+(rate₀+2048)+(rate₀+2114))+42)

theorem allows_arith {m sz : ℕ} (le : 1+m≤sz) (a b : ℕ) :
    2926*sz+3040+13244*(24*m+30+a*(1+m)+b)≤(13244*(30+a+b)+5966)*sz ∧
    18*sz+24+88*(24*m+30+a*(1+m)+b)≤(88*(30+a+b)+42)*sz := by
  have first := Nat.mul_le_mul_left a le
  have second := Nat.mul_le_mul_left b (show 1≤sz by omega)
  simp only [Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at second ⊢
  constructor <;> omega

structure Rates where
  time : ℕ
  space : ℕ
  bound : ∀{m sz : ℕ},1+m≤sz →
    2926*sz+3040+13244*budget₂ m≤time*sz ∧ 18*sz+24+88*budget₂ m≤space*sz

def rates : Rates := ⟨joinRate,joinSpace,fun le => allows_arith le (rate₀+2048) (rate₀+2114)⟩

theorem Created.le_span
    (c : Created hs ranks d ((BlockState.primary hs).join left right).ret cache table t J back frame next used)
    (dis : Disjoint left.lines right.lines) :
    1+(c.obj.left.lines∪c.obj.right.lines).card≤span left.lines right.lines := by
  have eq : ((BlockState.primary hs).join left right).ret.lines=left.lines∪right.lines :=
    (BlockState.primary hs).join_set _ _ dis
  rw [←c.obj.points,←c.points,←c.canonical,←chain_length,c.points,eq]
  unfold span
  have := hull_length left.lines right.lines
  omega

theorem Created.bill_first
    (c : Created hs ranks d out cache table t J back frame next used)
    {sz : ℕ} (le : 1+(c.obj.left.lines∪c.obj.right.lines).card≤sz) :
    useTime sz used+8316*credit₀ c.issue.native.cm≤rates.time*sz ∧
    useSpace sz used≤rates.space*sz := by
  obtain ⟨time,space⟩ := rates.bound le
  have h := c.issue.funded
  have bound : budget₁ (c.obj.left.lines∪c.obj.right.lines).card ≤
      budget₂ (c.obj.left.lines∪c.obj.right.lines).card := Nat.le_add_right ..
  unfold useTime useSpace
  constructor <;> omega

theorem Created.bill_two
    (c : Created hs ranks d out cache table (fetch target) J back frame next used)
    {sz spent : ℕ} (le : 1+(c.obj.left.lines∪c.obj.right.lines).card≤sz)
    (V : Second c.issue.native p take)
    (total : used+spent≤44*(effort (c.obj.left.lines∪c.obj.right.lines).card c.b+V.ticks)+9) :
    useTime sz used+tailTime used spent+13244*credit₀ V.ans.state≤rates.time*sz ∧
    useSpace sz used+2*spent≤rates.space*sz := by
  obtain ⟨time,space⟩ := rates.bound le
  obtain ⟨paid,size⟩ := c.issue.paid_two c.canonical V total
  unfold bill at paid
  unfold useTime useSpace tailTime
  constructor <;> omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
