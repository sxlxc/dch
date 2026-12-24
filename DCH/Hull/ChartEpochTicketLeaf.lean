module

public import DCH.Hull.ChartEpochTicketPair
import Mathlib.Tactic

/-! Deletion in a rank-zero block from the live registry to the next query. The publication and the resident deletion share one potential. -/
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

local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock

theorem Serving.room (old : Serving a s h c f A) (eq : s.heap=h ∪ frame) :
    s.size≤c.space h f+frame.keys.card := by
  obtain ⟨_,_,archive,_⟩ := old.index.expand
  unfold Store.size
  rw [eq,Finmap.keys_union]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right archive.index.space _)

set_option maxRecDepth 4096 in
theorem Serving.leaf_choice (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    ∃t k g e n,
      let d := atExtra c e
      (eraseWith alt).Runs s t n (c.space h f+5+retireRoom j+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project k) c.root ∧
      d.space k g≤c.space h f+12 ∧
      n+d.potential g b.data.idx≤c.potential f a.data.idx+
        Epoch.Registry.rate*(j+1)+8*j+retirePrice j+charge j+406 := by
  let b := (a.erase p big live).ret
  let l := a.book.tag p
  obtain ⟨r,after,go,heap,sep,entry,index,growth⟩ :=
    old.begin_choice eq dis p big live arg alt (fun _ => bottom)
  have journal := Owner.bottom_journal a p big live bottom
  rw [journal] at entry
  have final : b.data.idx=(batch b a.data.idx [.publish [l] [],.erase l]).ret.data := by
    have id := (erase_exact a p big live).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have history := erase_entry (pre:=[]) (ids:=[l]) (rs:=[]) (tail:=[.erase l]) a p big live journal
  have ok := entry.retirement_legal history
  obtain ⟨t,k,g,e,n,run,out,apart,active,stop,layer_,space,paid⟩ :=
    entry.retire_erase index heap sep big ok final
  have full := Routine.seq_runs (port 0) go run
  have size := old.room eq
  exact ⟨t,k,g,e,_,full.mono le_rfl (by omega),out,apart,active,stop,layer_,by omega,by omega⟩

set_option maxRecDepth 4096 in
theorem Serving.erase_leaf (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    ∃t k g e n,
      let d := atExtra c e
      erase.Runs s t n (c.space h f+5+retireRoom j+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project k) c.root ∧
      d.space k g≤c.space h f+12 ∧
      n+d.potential g b.data.idx≤c.potential f a.data.idx+
        Epoch.Registry.rate*(j+1)+8*j+retirePrice j+charge j+406 :=
  old.leaf_choice eq dis p big live arg Owner.Solo.complete bottom

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
