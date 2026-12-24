module

public import DCH.Hull.ChartSlotOwnerPinSoloCommands
public import DCH.Hull.ChartEpochTicketLeaf
import Mathlib.Tactic

/-! Return the selected join's physical journal on the very same private memory as the active epoch index. -/
/-! Project the tagged history at every position in the linked queue. Endpoint availability is tested on the corresponding intermediate tree. -/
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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}

/-- The ticket, slot and selected singleton join share the resident archive. -/
structure Selected (a : State hs baseHeap j) (s : Work 105) (h : Rows 6)
    (c : Config) (f : Fleet) (A : ArchiveRows) (p : Point) (live : p∈a.data.live)
    (S T : Finset Point) (right : Bool) : Prop where
  active : ∃scope,bank.SoloStored a ⟨s.extra,h⟩ c f p live S T right scope A
  root : s.extra (operand 105 1)=c.root
  index : LocalIndex c h f a.data.idx (s.extra (operand 105 2)) A

theorem Selected.serving (start : Selected a s h c f A p live S T right) :
    Serving a s h c f A := by
  obtain ⟨scope,prior⟩ := start.active
  exact ⟨⟨scope,prior.equipped⟩,start.root,start.index⟩

def primaryRoom (j n : ℕ) := 12*j+13*n+26
def primaryTime (j : ℕ) := Epoch.Registry.rate*(j+1)+504*j+3240

set_option maxRecDepth 4096 in
theorem Selected.begin_erase (start : Selected a s h c f A p live S T right)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (bottom : ¬Owner.rankZero a p live) (small : Owner.Solo.Short a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    let I := inputsAt false S T
    let I' := I.replace right p []
    let price := primaryRoom j (I.report I').length
    ∃r after n B fb,(handoff wires.erase bank.solo).Runs s r n (s.size+price) ∧
      n+Owner.Solo.credit I' ≤ Owner.Solo.credit I+primaryTime j ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧ r.extra (operand 105 1)=c.root ∧
      Isolated b a.data.idx plan.journal.ret r after c f B fb ∧ c.space after f≤c.space h f+price := by
  obtain ⟨scope,prior⟩ := start.active
  obtain ⟨r,after,n,go,paid,heap,sep,kept,cmds,same⟩ :=
    prior.erase_prefix big live eq dis arg seen bottom small
  have read : Preserves A.rows after := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := cmds.original.queue
    exact protect.read
  have index : LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A := by
    rw [protected_operands kept 2]
    exact start.index.move start.serving.read read same
  obtain ⟨B,fb,isolated⟩ := isolate cmds index
  have price := go.mono le_rfl (show _≤s.size+primaryRoom j
    (Owner.Solo.report S T right p).length from by
      unfold primaryRoom Owner.Solo.report
      simp only [Nat.add_assoc, le_refl])
  refine ⟨r,after,n,B,fb,price,?_,heap,sep,(protected_operands kept 1).trans start.root,
    isolated,prior.equipped.growth eq heap sep cmds.original.joint.live price.output_size⟩
  unfold primaryTime
  simp only [Nat.add_assoc] at paid ⊢
  exact paid


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
