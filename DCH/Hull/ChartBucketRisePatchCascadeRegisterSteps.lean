module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterLot
import Mathlib.Tactic

/-! A sequence of registry admissions preserves all projected records, installs the returned addresses, and pays a fixed space cost per page. -/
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
variable {pcs : List ℕ}
def Unused (c : Config) (xs : List ℕ) := xs.Nodup ∧ ∀i∈xs,¬c.active i

inductive Admissions (epoch : Epoch) (page : ℕ→ℕ) :
    Config → Fleet → Rows 6 → List ℕ → Config → Fleet → Rows 6 → Prop
  | nil {c : Config} {m : Fleet} {h : Rows 6} :
    Admissions epoch page c m h [] c m h
  | add {c mid post : Config} {m n b : Fleet} {h q k : Rows 6} {i hd : ℕ} {rest : List ℕ}
    (blank : Blank c m h (page i) hd)
    (step : NewPage c mid m n h q epoch i (page i) hd)
    (tail : Admissions epoch page mid n q rest post b k) :
    Admissions epoch page c m h (i::rest) post b k

theorem Unused.remaining_
    (old : Unused c (i::requested)) (step : NewPage c post m b h k epoch i p hd) :
    Unused post requested := by
  obtain ⟨away,nd⟩ := List.nodup_cons.mp old.1
  refine ⟨nd,?_⟩
  intro j hit active
  rcases (step.growth.active _).mp active with rfl|prior
  · exact away hit
  · exact old.2 _ (List.mem_cons_of_mem _ hit) prior

namespace Admissions
variable (admits : Admissions epoch page c m h requested post b k)
include admits

theorem valid (before : Detached c h m epoch) (pub : Public c h) :
    Detached post k b epoch ∧ Public post k := by
  induction admits with
  | nil => exact ⟨before,pub⟩
  | add blank step _ ih => exact ih step.detached (step.public_ pub blank.public_)

theorem images_ : images post b=images c m := by
  induction admits with
  | nil => rfl
  | add _ step _ ih => exact ih.trans step.images_eq

theorem space : post.space k b≤c.space h m+6*requested.length := by
  induction admits with
  | nil => simp
  | add _ step _ ih =>
    have bound := step.space
    rw [List.length_cons]
    omega

theorem potential : post.potential b epoch=c.potential m epoch := by
  induction admits with
  | nil => rfl
  | add _ step _ ih => exact ih.trans step.potential

theorem project (A : Finset ℕ) :
    Kept (Arena.project (mask h A)) (Arena.project (mask k A)) := by
  induction admits with
  | nil => exact fun _ _ rd => rd
  | add _ step _ ih => exact fun _ _ rd => ih _ _ (step.projected A _ _ rd)

theorem same_tag : post.tag=c.tag := by
  induction admits with
  | nil => rfl
  | add _ step _ ih => exact ih.trans step.growth.tag

theorem active (j : ℕ) : post.active j↔j∈requested ∨ c.active j := by
  induction admits with
  | nil => simp
  | add _ step _ ih => rw [ih,step.growth.active,List.mem_cons];tauto

theorem previous (j : ℕ) (hit : c.active j) : post.page j=c.page j := by
  induction admits with
  | nil => rfl
  | add _ step _ ih =>
    exact (ih ((step.growth.active _).mpr (Or.inr hit))).trans (step.growth.address _ hit)

theorem address (j : ℕ) (hit : j∈requested) : post.page j=page j := by
  induction admits with
  | nil => simp at hit
  | add _ step tail ih =>
    rcases List.mem_cons.mp hit with rfl|earlier
    · rw [tail.previous _ ((step.growth.active _).mpr (Or.inl rfl)),step.name,Function.update_self]
    · exact ih earlier

end Admissions


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
