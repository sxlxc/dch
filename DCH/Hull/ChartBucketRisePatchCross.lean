module

public import DCH.Hull.ChartBucketRisePatchShelterChild
import Mathlib.Tactic

/-! A split publication can be consumed without borrowing the opposite half's rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}


theorem directories_same {v' : Image} {n' : ℕ}
    (old : Resident h reg d hd image n ord nav)
    (new_ : Resident h reg d hd' v' n' ord' nav') :
    hd=hd' ∧ ord=ord' ∧ nav=nav' := by
  have eq := owned_identical old.receipt new_.receipt (fun _ _ h => h)
  subst ord'
  obtain ⟨_,read,first_,_⟩ := old.base.ports
  obtain ⟨_,hit,second_,_⟩ := new_.base.ports
  obtain rfl := Option.some.inj (read.symm.trans hit)
  obtain rfl := Word.ptr.inj (first_.symm.trans second_)
  exact ⟨rfl,rfl,owned_identical old.nav new_.nav (fun _ _ h => h)⟩

def Cross (h : Rows 6) (fb : Row) (tag : Point→ℕ) (A : Finset ℕ)
    (p d : ℕ) (e : Item ℕ) :=
  ∀{hd v n ord nav},Resident h p d hd v n ord nav →
    let mem := Arena.project (F:=4) (mask (spare h p d hd ord nav) A)
    Bounds id (Carry.slot mem) fb tag mem e

theorem crossed {e₁ : Item ℕ}
    (old : Resident h p d hd image n ord nav)
    (proof_ : let mem := Arena.project (F:=4) (mask (spare h p d hd ord nav) A)
      Bounds id (Carry.slot mem) fb tag mem e₁) :
    Cross h fb tag A p d e₁ := by
  intro hd' v n' os ns other
  obtain ⟨rfl,rfl,rfl⟩ := directories_same old other
  exact proof_

theorem free_bound
    (pub : NavigationPublishSplit.Published addr token fb tag h reg d hd image n ord nav st w)
    (vis : Visible addr token fb tag h reg hd st A) (num : Shield.Numeric h d A)
    (safe : A ⊆ (spare h reg d hd ord nav).keys)
    (free : ∀i,marker h d=some (.ptr i) → i∉A) :
    let mem := Arena.project (F:=4) (mask h A)
    Bounds id (Carry.slot mem) fb tag mem (PageResidentMachine.item reg st.dir) := by
  rw [spare_keys] at safe
  have off_ (i) (mem : i∈reg::d::hd::ord++nav) : i∉A :=
    fun bad => (Finset.mem_sdiff.mp (safe bad)).2 (List.mem_toFinset.mpr mem)
  obtain ⟨_,_,_,_,_,bound⟩ := Rise.operand pub vis num
    ⟨off_ _ (by simp),off_ _ (by simp),off_ _ (by simp)⟩ free id reg rfl
  exact Carry.to_slot bound

theorem around (h : Rows 6) (p d hd : ℕ) (ord nav : List ℕ) (A : Finset ℕ) :
    mask (spare h p d hd ord nav) A=mask h (A∪(p::d::hd::ord++nav).toFinset) := by
  apply Finmap.ext_lookup
  intro i
  simp only [mask_lookup,spare,Arena.clearedRows_lookup,List.mem_cons,List.mem_append,List.mem_toFinset,
    Finset.mem_union]
  split_ifs <;> first | rfl | tauto

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
