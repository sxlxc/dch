module

public import DCH.Hull.ChartEpochTicketCleanSpace
import Mathlib.Tactic

/-! Run a build followed by deletions in any order, including points initially hidden in the same tree. -/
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


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Slot.Primary.Grove.Cleanup (perPath)
open Parametric.Outer Kinetic.Tournament
open LowHistory (Request issued)
namespace DeferredEdits
variable {past : Archived rep j} {R : Finset Point} {xs : List Request}


open Mixed (insertions)
open Mixed.Forest (unitPrice quartic_length)
variable {ps ds : List Point}

def deletions (ds : List Point) : List Request := ds.map (fun p => (true,p))
def requests (ps ds : List Point) := insertions ps++deletions ds

theorem delete_model (ok : ds.Nodup) (present : ds.toFinset⊆S) (small : Small j n) :
    Allowed j S R n (deletions ds) ∧ LowHistory.result S (deletions ds)=S \ ds.toFinset ∧
      issued n (deletions ds)=n := by
  induction ds generalizing S R with
  | nil => simp [deletions,Allowed,LowHistory.result,LowHistory.issued]
  | cons p ds ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    rw [List.toFinset_cons] at present
    have hit := present (Finset.mem_insert_self _ _)
    have sub : ds.toFinset⊆S.erase p := by
      intro q h
      have ne : q≠p := by rintro rfl;exact fresh (List.mem_toFinset.mp h)
      exact Finset.mem_erase.mpr ⟨ne,present (Finset.mem_insert_of_mem h)⟩
    obtain ⟨tail,out,done⟩ := ih (R:=suspended (S.erase p) (Insert.insert p R)) rest sub
    refine ⟨⟨hit,small,tail⟩,?_,done⟩
    change LowHistory.result (S.erase p) (deletions ds)=_
    rw [out,List.toFinset_cons]
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
    tauto

theorem model (ok : ps.Nodup) (fresh : Disjoint ps.toFinset S)
    (del : ds.Nodup) (present : ds.toFinset⊆S ∪ ps.toFinset)
    (room : n+ps.length≤2^(j+1)) (small : Small j (n+ps.length)) :
    Allowed j S ∅ n (requests ps ds) ∧
    LowHistory.result S (requests ps ds)=(S ∪ ps.toFinset) \ ds.toFinset ∧
    issued n (requests ps ds)=n+ps.length := by
  induction ps generalizing S n with
  | nil =>
    simp only [List.toFinset_nil,Finset.union_empty,List.length_nil,Nat.add_zero] at *
    exact delete_model del present small
  | cons p ps ih =>
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp ok
    rw [List.toFinset_cons] at fresh
    have new_ : p∉S := Finset.disjoint_left.mp fresh (Finset.mem_insert_self _ _)
    have apart : Disjoint ps.toFinset (Insert.insert p S) := by
      apply Finset.disjoint_left.mpr
      intro q hq h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact miss (List.mem_toFinset.mp hq)
      exact Finset.disjoint_left.mp fresh (Finset.mem_insert_of_mem hq) h
    have eq : S ∪ (p::ps).toFinset=Insert.insert p S ∪ ps.toFinset := by
      ext q;simp
    rw [eq] at present ⊢
    rw [List.length_cons,show n+(ps.length+1)=n+1+ps.length by omega] at room small ⊢
    obtain ⟨tail,out,done⟩ := ih ok apart present room small
    obtain ⟨k,limit,hk⟩ := small
    exact ⟨⟨new_,by omega,.inr ⟨k,by omega,hk⟩,Finset.notMem_empty _,tail⟩,out,done⟩

set_option exponentiation.threshold 300 in
theorem first_1023 (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{s : Work 105},Cold s 256 → ∀ps ds : List Point,ps.Nodup → ps.length≤1023 →
      ds.Nodup → ds.toFinset⊆ps.toFinset →
      ∃t w,∃ b : State hs baseHeap 256,∃m q future,
        Trace s t w (rate*2^256+s.heap.keys.card) (requests ps ds) ∧
        StampedChart hs 256 t s.heap future b m q ∧
        b.data.live=ps.toFinset \ ds.toFinset ∧ b.data.count=ps.length ∧
        w+measured.cleanCredit b q (2*rankBudget 256) future≤
          measured.credit (startState hs 256) 0+unitPrice measured hs 256*(ps.length+ds.length) := by
  obtain ⟨rate,bounded⟩ := space hs
  refine ⟨rate,?_⟩
  intro s old ps ds ok size del sub
  have few : ds.length≤ps.length := by
    simpa only [List.toFinset_card_of_nodup ok,List.toFinset_card_of_nodup del] using Finset.card_le_card sub
  have small : Small 256 ps.length :=
    ⟨1,size.trans_lt (by decide),by decide⟩
  obtain ⟨valid,set_,num⟩ := model (n:=0) (j:=256) (S:=∅) ok (by simp) del (by simpa using sub)
    (by rw [Nat.zero_add];exact size.trans (by decide)) (by rwa [Nat.zero_add])
  have len : (requests ps ds).length=ps.length+ds.length := by simp [requests,insertions,deletions]
  have lim : (requests ps ds).length≤256^4 := by rw [len];omega
  obtain ⟨t,w,b,m,q,future,run,ready,left,right,_,paid⟩ :=
    bounded le_rfl old _ valid (quartic_length le_rfl lim)
  rw [set_,Finset.empty_union] at left
  rw [num,Nat.zero_add] at right
  rw [len] at paid
  exact ⟨t,w,b,m,q,future,run,ready,left,right,paid⟩

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
