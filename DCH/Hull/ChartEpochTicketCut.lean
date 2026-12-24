module

public import DCH.Hull.ChartEpochTicketRetire
import Mathlib.Tactic

/-! A single retirement from the raw journal without an endpoint or root precondition. The proof retains the private navigation footprint for reuse. -/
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

/-- For a pure retirement the plan has no new report handles to check. -/
theorem Prepared.retirement_legal {keep : BlockImage j → Prop} (old : Prepared a idx (.publish ids []::cs) s h c f A keep)
    (legal : ∀ᶠ η in PositiveLimit,Nonempty
      (PublicationEntry baseHeap.toVerticalHeap a.book.decode a.book.tag j idx ids [] η)) :
    Buckets.Stream.Legal c idx ids a.book.tag [] := by
  exact publication_legal old.registry.forget legal

def retireRoom (j : ℕ) := 14*j^4+18
def retirePrice (j : ℕ) := Buckets.Stream.cost navTime j 0 1 0+Buckets.Renew.rate keyTime navTime+72

theorem retire_peak (c : Config) (h : Rows 6) (f : Fleet) (idx : Buckets.Epoch) (l : ℕ) :
    maximum c idx h f [l] [] = c.space h f+retireRoom c.exponent := by
  change c.space h f+8*1+1+(14*c.exponent^4+7)+(1+1)=_
  unfold retireRoom
  omega

theorem retire_price (c : Config) (idx : Buckets.Epoch) (l : ℕ) (ticket : Point→ℕ) :
    allowance navTime c idx [l] ticket []+work keyTime navTime c idx []+72 =
      retirePrice c.exponent := by
  change Buckets.Stream.cost navTime c.exponent 0 1 0+Buckets.Renew.rate keyTime navTime*1+72=_
  rw [Nat.mul_one];rfl

theorem Prepared.room {keep : BlockImage j → Prop} (old : Prepared a idx cs s h c f A keep) (eq : s.heap=h ∪ frame) :
    s.size ≤ c.space h f+frame.keys.card := by
  obtain ⟨_,_,_,archive,_⟩ := old.data
  unfold Store.size
  rw [eq,Finmap.keys_union]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right archive.index.space _)

set_option maxRecDepth 4096 in
theorem Prepared.retire {keep : BlockImage j → Prop} (old : Prepared a idx (.publish [l] []::cs) s h c f A keep)
    (local_ : LocalIndex c h f idx (s.extra (operand 105 2)) A)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (flag : machine.Guard s)
    (big : 256≤j) (legal : Buckets.Stream.Legal c idx [l] a.book.tag []) :
    let cmd := Sentinels.Symbolic.Call.publish [l] []
    let out := (one a idx cmd).ret.data
    ∃i r t g e cost k,
      let d := atExtra c e
      s.extra machine.cursor=.ptr i ∧ s.heap.lookup i=some r ∧ decide (r 1=.nil)=Driver.kind cmd ∧
      (machine.callee cmd).Runs (machine.loaded s i r) t cost
        (c.space h f+retireRoom j+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Prepared a out cs t k d g A keep ∧ LocalIndex d k g out (t.extra (operand 105 2)) A ∧
      d.space k g≤c.space h f+7 ∧
      cost+d.potential g out≤c.potential f idx+retirePrice j := by
  obtain ⟨i,r,t,g,e,time,k,ptr,rd,kind,call,_,heap,sep,_,next,step,side,cat,paid,space,_⟩ :=
    old.renew rfl rfl eq apart flag big legal (.inl rfl)
  obtain ⟨tags,decode,level⟩ := old.registry.naming
  have tree : (one a idx (.publish [l] [])).ret.data.tree=idx.tree := by
    rw [←JournalAdapter.project a decode tags level,←Buckets.Stream.actual_eq,Buckets.Payload.tree]
    rfl
  have index := local_.retire step next (fun src row cut => cat src row cut rfl) tree
  rw [retire_peak,level] at call
  refine ⟨i,r,t,g,e,_,k,ptr,?_,kind,call,heap,sep,next,?_,?_,?_⟩
  · rw [eq];exact Buckets.First.retain h frame _ _ rd
  · rw [side];exact index
  · exact space
  · rw [Nat.add_assoc (c.potential f idx),Nat.add_assoc (c.potential f idx),retire_price,level] at paid
    exact paid

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
