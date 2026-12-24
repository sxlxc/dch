module

public import DCH.Hull.ChartSlotOwnerPinSoloGuard
public import DCH.Hull.ChartEpochTicketBorrow
import Mathlib.Tactic

/-! Run the singleton branch in the controller bank and produce a registered command queue. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ} {J T₀ : Rows 9}
  {S T : Finset Point} {side : Bool} {left right : List Merger.Physical.Cell}
  {l₀ r₀ child leaf root : ℕ} {fork : Slot.Primary.Wire.Mounted J H dir S T left right l₀ r₀ child leaf root}

set_option maxRecDepth 4096 in
theorem Bank.solo_runs (big : 256≤j) (live : p∈a.data.live)
    (heap : t.heap=h ∪ frame) (apart : h.Disjoint frame)
    {v : Roster.Image (a.erase p big live).ret} {addr : Address → ℕ}
    (post : W.Entry (a.erase p big live).ret v addr td (a.erase p big live).ret.book ⟨t.extra,h⟩ scope)
    (hit : i∈td.ids) (coord : td.coord i=p)
    (old : Holds c a dir table ids (Y.gather (loaded W t)) x w H mate fb book name td v.live)
    (safe : Outside c h w book td v.live) (kept : Protected A h c f w book H mate td v.live fb)
    (fleet : Residents (hp:=hp) c f a.data.idx h w book td v.live)
    (input : (Y.gather (loaded W t)).reg 38=.ptr i) (seen : Visible a p live)
    (bottom : ¬Owner.rankZero a p live) (small : Owner.Solo.Short a p live)
    (issued : Owner.Solo.At a p live table x fork side) (fr : Owner.Solo.Context issued T₀) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    let I := inputsAt false S T
    let I' := I.replace side p []
    ∃r after n, Y.solo.Runs t r n (t.size+12*j+13*(I.report I').length+26) ∧
      n+Owner.Solo.credit I' ≤ Owner.Solo.credit I+504*j+3232 ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → r.extra i=t.extra i) ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
      (∀i∈c.area f,after.lookup i=h.lookup i) := by
  obtain ⟨full,z,M,μ,next,inner,row,time,run,budget,num,priorCut,before,_,_,eq,sep,_,update,spare,keys,queue,trip⟩ :=
    Owner.Solo.registered_runs a p big live old post.indexed.unique hit coord input seen bottom issued fr small
  have go := Y.branchWith_runs (t:=t) Owner.Solo.complete run
  have mod_ := Repointed.of_split before eq sep keys
  obtain ⟨after,cut,contacts,stable⟩ := mod_.restore safe heap apart (area post) hit old.contacts
  obtain ⟨trim,separate⟩ := update.trim (Y.save_retained t full after) cut
  have moved := mod_.trim heap apart cut.split
  obtain ⟨now,stable_⟩ := moved.residents fleet
  have protected_ := moved.archive kept heap apart before eq cut.split ⟨spare.spare⟩
  rw [priorCut] at protected_
  have track := Y.track post stable (level_of_layout update.layout)
  have extra := protected_.borrow trim.read trim.apart separate now.away
  have actual : ReadyQueue c (fixedRows M z μ) row ((Y.save t full).extra (Y.saved 19))
      (emitErase a p big live).journal.ret := by
    rw [Y.save_private _ (by decide) (by decide) (by decide)]
    exact queue
  have readable := actual.more (Buckets.PairPage.mask_keep z (packedRows M μ))
  refine ⟨_,after,time+2,go.mono le_rfl (max_le (by omega) le_rfl),?_,cut.split,cut.apart,
    fun i hi => Y.save_kept i hi,
    ⟨⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,x,z,M,μ,row,next,name,track,
      trim,separate,contacts,now.away,protected_,trivial,readable⟩,
      borrowed A (fixedRows M z μ) row,row,?_,rfl,fun q hit => Option.some.inj (protected_.cut q hit),
      ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,x,z,M,μ,row,next,name,track,
        trim,separate,contacts,now.away,extra,trivial,readable⟩,
      actual.more (Buckets.First.retain _ _)⟩,stable_⟩
  · clear * - budget
    omega
  · intro i hi
    exact Finmap.mem_union.mpr (.inr hi)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
