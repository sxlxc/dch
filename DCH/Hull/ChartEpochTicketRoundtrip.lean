module

public import DCH.Hull.ChartEpochTicketFirstRank
import Mathlib.Tactic

/-! Charge an entire insertion and deletion on the very same physical chart. -/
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


def removePrice (j : ℕ) :=
  Epoch.Registry.rate*(j+1)+8*j+retirePrice j+charge j+406

/- Two complete calls. The second uses precisely the heap and saved state
left by the first. Its rank test and journal both follow from insertion. -/
def Cycle (hs : Merger.Spec ops rep φ C) (s : Work 105)
    (p : Point) (big : 256≤j) : Prop :=
    let a := startState hs j
    ∃(room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live),
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      let cap := initialSpace j front clock
      ∃live : p∈b.data.live,
        let e := (b.erase p big live).ret
        ∃(r t : Work 105) (h k : Rows 6) (c d : Config) (f g : Fleet) (B : ArchiveRows) (n l : ℕ),
          initialAdd.Runs s r n (s.size+cap) ∧
          r.heap=h ∪ s.heap ∧ h.Disjoint s.heap ∧ Serving b r h c f B ∧
          b.data.live={p} ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project h) c.root ∧
          erase.Runs (nextRequest r p) t l (7*cap+5+retireRoom j+s.size+reserve j) ∧
          t.heap=k ∪ s.heap ∧ k.Disjoint s.heap ∧ Serving e t k d g B ∧
          e.data.live=∅ ∧ Layer mutableBase j e.data.idx e.book.tag (Arena.project k) d.root ∧
          d.space k g≤7*cap+12 ∧ n+l+d.potential g e.data.idx≤
            initialPrice j front clock+removePrice j

set_option maxRecDepth 4096 in
theorem Cold.roundtrip (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p) :
    Cycle hs s p big := by
  unfold Cycle
  dsimp only
  obtain ⟨room,fresh,r,h,c,f,n,B,addRun,heap,dis,active,_,_,layer_,_,_,size,paid⟩ := cold.add hs p big arg
  let b := ((startState hs j).add p big room fresh).ret
  obtain ⟨live,rank,only⟩ := first_rank hs p big room fresh
  obtain ⟨t,k,g,e,l,run,out,apart,post,_,_,space,cost⟩ :=
    (active.nextRequest p).erase_leaf heap dis p big live (next_argument r p) rank
  have layer2 := post.layer
  rw [post.root] at layer2
  have last := (b.erase_ok p big live base_mono).2.1
  change b.data.live={p} at only
  rw [only,Finset.erase_singleton] at last
  refine ⟨room,fresh,live,r,t,h,k,c,atExtra c e,f,g,B,n,l,addRun,heap,dis,active,
    only,layer_,run.mono le_rfl ?_,out,apart,post,last,layer2,?_,?_⟩
  · unfold Store.size
    omega
  · omega
  · unfold removePrice
    omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
