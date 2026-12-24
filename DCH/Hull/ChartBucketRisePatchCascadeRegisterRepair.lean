module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterSupply
import Mathlib.Tactic

/-! Recover all outstanding admissions from the deterministic parent repair and the actual allocation used to post its log. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}

theorem repair_pending {time peak}
    (data : Data c m own source fb epoch.tree.fresh height parent a)
    (agree : Agree c epoch.tree.fresh page)
    (tagged : (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (early : parent.1<epoch.tree.fresh) (higher : j≤epoch.tree.fresh) (positive : 0<degree c.exponent)
    (fresh_ : Carry.Fresh epoch.tree.fresh (height+1) (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (ok : Prepared c fb u (c.page parent.1) a (m (c.page parent.1))
      (protect trash above) marker_ (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c page (height+1) lhs) (key c page (height+1) rhs) d de ls cell rs)
    (live : protect trash above⊆u.heap.keys)
    (pending : Suspended c u trash stack)
    (degree_ : u.reg 58=.scalar ((degree c.exponent:ℕ):ℝ))
    (inside : (a.mask (c.page parent.1)).toFinset⊆remaining)
    (less : above⊆remaining)
    (old : Raw page c.tag (visible u.heap trash remaining) fb (u.reg 57) (.ptr (page parent.1))
      (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events)
    (origin : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (site : Site post b (c.page parent.1) a (m (c.page parent.1)))
    (queued : Pending post b source (visible u.heap trash remaining) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events)
    (go : repair.Runs u dst time peak) :
    Desk post b epoch after dst.heap ∧ Pending post b source (visible dst.heap trash above) fb c.tag (dst.reg 57)
      (growth c x epoch.tree.fresh j (height+2) parent).events := by
  obtain ⟨v,done,branch⟩ := select ok live positive
  have raw := done.raw inside less
  have log := old.mono raw
  rw [←done.saved 57 (by decide)] at log
  have answer := done.answer j data agree tagged early (done.release ok live pending)
    ((done.saved 58 (by decide)).trans degree_)
  have reserve : protect trash above⊆v.heap.keys :=
    (live_mask ok.free live).trans (Payload.kept done.kept)
  obtain ⟨out,added⟩ := done.effects desk site ok live
  rcases branch with ⟨full,test,call⟩|⟨room,test,call⟩
  · obtain ⟨t,run,appended,next_,ev,q,events,name,addr,record_⟩ :=
      dispatch_record answer fresh_ tagged full early higher agree reserve log
    obtain ⟨last,flag⟩ := next_.flag
    have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test
      (Routine.seq_runs 62 call (Routine.seq_runs 62 run last))
    obtain rfl := PairPage.identical go exec
    obtain ⟨r,hdr,ptr,blank,save⟩ := added full
    obtain rfl := Word.ptr.inj (addr.symm.trans ptr)
    have older := vacant_tail (trash:=trash) save inside less
    have preserve : Preserves (visible v.heap trash above) (visible t.heap trash above) :=
      masked_keep appended.available (Finset.Subset.refl _)
    let pg := Function.update page ev.sibling q
    have tailKeep := masked_keep older (Finset.Subset.refl source.keys)
    rw [masks (S:={q,hdr})] at tailKeep
    have slots := (queued.slots_ old).move tailKeep
    have support : Preserves source (mask (visible v.heap trash above) {q,hdr}) :=
      fun _ _ rd => older _ _ (queued.2.1 _ _ rd)
    have stable := masked_keep preserve (Finset.Subset.refl source.keys)
    refine ⟨out.keep appended.available,?_,
      fun _ _ rd => preserve _ _ (raw _ _ (queued.2.1 _ _ rd)),pg,.ptr (pg j),record_,?_⟩
    · rw [events]
      exact supply_more origin fresh_ tagged name queued.1
    · rw [events]
      apply Vacancies.add (hd:=hdr)
      · rw [show pg ev.sibling=q from Function.update_self ..]
        exact (blank.hideSource support).relocate stable (fun _ _ hit => hit)
      rw [show pg ev.sibling=q from Function.update_self ..]
      apply slots.relocate (masked_keep stable (Finset.Subset.refl _)) (fun _ _ hit => hit)
      intro i hi
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hi
      apply Function.update_of_ne
      rw [name]
      exact (fresh_.below e mem e.sibling (by simp)).ne
  have closed := settle answer fresh_ tagged room agree log
  obtain ⟨last,flag⟩ := closed.flag
  have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test (Routine.seq_runs 62 call last)
  obtain rfl := PairPage.identical go exec
  obtain ⟨y,fixed⟩ := Carry.fits (z:=parent) tagged room x
  refine ⟨out,?_⟩
  rw [Carry.growth_succ,Carry.next,fixed,Sentinels.Symbolic.attach]
  have moved := queued.move raw
  rw [←done.saved 57 (by decide)] at moved
  exact moved


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
