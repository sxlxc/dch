module

public import DCH.Hull.ChartBucketRisePatchStorage
import Mathlib.Tactic

/-! A published page still satisfies the resident ownership invariant. The old arena membership of the local navigation rows discharges the separation obligations without trusting the contents of rewritten rows. -/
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

open Patch (Shell Ports Mutation)
variable {face_ : Shell} {pin_ pin' : Ports} {R₀ : Finset ℕ}

structure Houses (h : Rows 6) (a : Layout) (f : Shell) (p : Ports) (A : Finset ℕ) : Prop where
  desc : a.descriptor=f.descriptor
  header : a.header=f.header
  face : Patch.Face (Arena.project h) f p
  group : A⊆a.history.toFinset
  low : f.low∈a.history
  high : f.high∈a.history

theorem Houses.mark (shell : Houses h a face_ pin_ A) :
    marker h a.descriptor=some (.ptr face_.mark) := by
  obtain ⟨_,_,desc⟩ := shell.face.desc
  obtain ⟨r,rd,shape⟩ := LeafPage.Numeric.physical desc
  have eq : r 2=.ptr face_.mark := congrFun shape 2
  rw [Shield.marker,shell.desc,rd,Option.map_some,eq]

theorem Houses.sub (shell : Houses h a face_ pin_ A) :
    A ∪ face_.mutable ⊆ Insert.insert face_.page (Insert.insert a.descriptor a.history.toFinset) := by
  refine Finset.union_subset ?_ ?_
  · exact fun _ hit => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (shell.group hit))
  simp [Patch.Shell.mutable,Finset.insert_subset_iff,Finset.singleton_subset_iff,shell.desc,shell.low,shell.high]

theorem Houses.renew (shell : Houses h a face_ pin_ A)
    (resident : Reserved c m h face_.page a)
    (made : Patch.Mounted (Arena.project k) face_ pin')
    (change_ : Mutation h k (A∪face_.mutable)) : Reserved c m k face_.page a := by
  have installed : Houses k a face_ pin' A :=
    ⟨shell.desc,shell.header,made.toFace,shell.group,shell.low,shell.high⟩
  have guard_ := change_.enlarge shell.sub
  have rep := resident.physical.contents
  have field := shell.desc
  have header := shell.header
  obtain ⟨_,page,_⟩ := rep.tip.field
  obtain ⟨j,i,desc,ptr,_,old⟩ := rep.tip.descriptor
  obtain ⟨_,pageFree,_⟩ := exposed (a:=a) (h:=h) page
  obtain ⟨_,descFree,live⟩ := exposed (a:=a) (h:=h) desc
  have eq : i=face_.mark := by
    have at_ := shell.mark
    rw [Shield.marker,live,Option.map_some,ptr] at at_
    exact Word.ptr.inj (Option.some.inj at_)
  subst i
  refine ⟨retainStorage resident.physical field header shell.face made guard_ ?_ ?_ ?_ ?_,resident.private_,?_⟩
  · intro u hu
    have hit : u.address∈cells a.children := List.mem_map_of_mem hu
    have no : u.address∉a.history := by
      intro mem
      exact (alive (alive (rep.nav.managed.live (List.mem_toFinset.mpr mem))).1).2 hit
    simp [no,show u.address≠face_.page from fun eq => pageFree (eq ▸ hit),
      show u.address≠a.descriptor from fun eq => descFree (eq ▸ hit)]
  · intro i hi
    have one : i≠face_.page := fun eq => rep.base.resident_external (eq ▸ hi)
    have two : i≠a.descriptor := fun eq => rep.tip.external.2.2 (eq ▸ hi)
    simp [one,two,rep.external.2.2 i hi]
  · rw [←header]
    simp [rep.base.distinct.symm,rep.tip.external.1.symm,rep.external.2.1]
  · have real_ := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some old)
    simp only [NavigationCommit.core,NavigationRenewal.sourceRows,
      NavigationProtectedRefresh.cleared_keys,Finset.mem_sdiff,List.mem_toFinset,List.mem_cons,
      List.not_mem_nil,or_false,not_or] at real_
    simp [real_.2.1,real_.2.2,real_.1.2.2]
  · intro i current
    exact resident.tip i (shell.mark.trans (installed.mark.symm.trans current))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
