module

public import DCH.Hull.ChartSlotOwnerPinSoloPaired
import Mathlib.Tactic

/-! A positive slot containing two or more points and fitting one chunk needs no external endpoint lookup hypothesis. -/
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

private theorem chain_size (S : Finset Point) : (UpperChain S).length≤S.card := by
  simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
  exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)

theorem Selected.lines (start : Selected a s h c f A p live S T right) :
    Owner.removedLines a p live = S∪T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_⟩ := start.active
  exact issued.lines

theorem Selected.short (start : Selected a s h c f A p live S T right)
    (big : 256≤j) (seen : p∈UpperChain (S∪T))
    (two : 1<(S∪T).card) (few : (S∪T).card<2*rankBudget j) :
    Visible a p live ∧ ¬Owner.rankZero a p live ∧ Owner.Solo.Short a p live ∧
      (Owner.Solo.changed a p big live).length<2*rankBudget j := by
  have old : (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).lines=S∪T := start.lines
  have before := (chain_size _).trans_lt few
  refine ⟨by rw [Visible,old];exact seen,?_,by rw [Owner.Solo.Short,start.lines];exact before,?_⟩
  · intro bottom
    rw [←old,Owner.leaf_lines a p live bottom,Finset.card_singleton] at two
    exact (lt_irrefl _ two)
  · unfold Owner.Solo.changed Owner.chain
    have changed :
        ((BlockState.primary hs).erase (a.data.frame.epoch.head.blocks.get (Slot.target a p live)) p).ret.lines=
          (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).lines.erase p :=
      (BlockState.primary hs).erase_set _ _ (target_member a p live)
    rw [erased_target,changed,old]
    exact (chain_size _).trans_lt ((Finset.card_le_card (Finset.erase_subset p _)).trans_lt few)

set_option maxRecDepth 4096 in
theorem Selected.erase_short {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (start : Selected a s h c f A p live S T right)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : p∈UpperChain (S∪T))
    (two : 1<(S∪T).card) (few : (S∪T).card<2*rankBudget j)
    (paired : PairedRoot a.data.idx) :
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
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧ PairedRoot b.data.idx ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+price+7*lines ∧
      w+Owner.Solo.credit I'+d.potential g b.data.idx ≤
        Owner.Solo.credit I+c.potential f a.data.idx+soloTime j extra unitCost clock := by
  obtain ⟨shown_,higher,small,after⟩ := start.short big seen two few
  have found := paired.short c _ _ (Nat.add_pos_left (by decide) _) after
  obtain ⟨t,k,d,g,w,B,go,heap,apart,next_,rest⟩ :=
    start.erase factor eq dis big arg shown_ higher small found
  exact ⟨t,k,d,g,w,B,go,heap,apart,next_,start.paired big shown_ small paired found,rest⟩


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
