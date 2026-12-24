module

public import DCH.Hull.ChartSlotOwnerPinSoloEntry
import Mathlib.Tactic

/-! An entire positive-rank visible erasure, from the input coordinates to the next represented epoch. -/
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

abbrev eraseSolo := Terminal.erase

/-- Primary time includes registry lookup and point recovery. The middle term
charges endpoint search and publication, and the last term pays for erasure. -/
def soloTime (j extra unitCost clock : ℕ) :=
  primaryTime j+1+extra+unitCost*clock+charge j+248

private theorem cycle_cost {n w prior final extra coeff clock x y j : ℕ}
    (pay : n+y≤x+primaryTime j)
    (paid : w+final≤prior+extra+coeff*clock+charge j+248) :
    n+1+w+y+final≤x+prior+soloTime j extra coeff clock := by
  unfold soloTime;omega

set_option maxRecDepth 4096 in
theorem Selected.erase {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (start : Selected a s h c f A p live S T right)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (bottom : ¬Owner.rankZero a p live) (small : Owner.Solo.Short a p live)
    (found : Buckets.Renew.Available c a.data.idx
      (Writer.reports (rankBudget j) (Owner.Solo.changed a p big live))) :
    let b := (a.erase p big live).ret
    let I := inputsAt false S T
    let I' := I.replace right p []
    let price := primaryRoom j (I.report I').length
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let clock := (one b a.data.idx (.publish ids rs)).time
    let lines := ids.length+Buckets.Stream.count rs
    let extra := allowance navTime c a.data.idx ids b.book.tag rs
    ∃t k d g w B,eraseSolo.Runs s t w
        (c.space h f+price+residentRoom j lines clock+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+price+7*lines ∧
      w+Owner.Solo.credit I'+d.potential g b.data.idx ≤
        Owner.Solo.credit I+c.potential f a.data.idx+soloTime j extra unitCost clock := by
  let b := (a.erase p big live).ret
  let ids := (Owner.Solo.prior a p live).map a.book.tag
  let reports := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
  obtain ⟨r,after,n,B,fb,go,pay,heap,sep,root,isolated,growth⟩ :=
    start.begin_erase eq dis big arg seen bottom small
  have journal := Owner.Solo.short_journal a p big live seen small
  have history := Receipts.erase a p big live
  rw [journal] at isolated history
  have last : b.data.idx=(batch b a.data.idx [.publish ids reports,.erase (a.book.tag p)]).ret.data := by
    have correct := (erase_exact a p big live).index
    unfold Journal.publish at correct
    rw [journal] at correct
    exact correct
  obtain ⟨t,k,d,g,w,run,out,apart,ready,stop,layer_,room,paid⟩ :=
    isolated.publish_erase factor heap sep root big history found last
  have full := Routine.seq_runs (port 0) go run
  have size := start.serving.room eq
  refine ⟨t,k,d,g,_,B,full.mono le_rfl ?_,out,apart,ready,stop,layer_,
    room.trans (Nat.add_le_add_right growth _),cycle_cost pay paid⟩
  clear * - size growth
  omega


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
