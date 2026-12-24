module

public import DCH.Hull.ChartBucketRisePatchPort
import Mathlib.Tactic

/-! The driver keeps its head and cursor while the hierarchy machine uses its own registers. Returning the root side costs two pointer reads. -/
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

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

@[simp] theorem aux_lane (j : Fin 7) : degreeSlot≠high j := by
  intro eq
  have same := congrArg Fin.val eq
  change PageKeyMachine.Width+64+0=PageKeyMachine.Width+47+16+2+j.val at same
  omega

@[simp] theorem lanes_eq {d f : Fin 7} : high d=high f ↔ d=f := by
  refine ⟨fun eq => ?_,fun h => congrArg _ h⟩
  have same := congrArg Fin.val eq
  change Carry.size+d.val=Carry.size+f.val at same
  exact Fin.ext (Nat.add_left_cancel same)

theorem work_runs {onSplit : Local} {dst_ : Up.Wide} {time space : ℕ} (s₁ : Renew.Mem)
    (run : (routed onSplit).Runs ((base s₁).extend ((wide s₁).extra (K:=16))) dst_ time space) :
    ∃v,(work onSplit).Runs s₁ v time space ∧ v.heap=dst_.heap ∧
      (∀j,v.reg (high j)=s₁.reg (high j)) ∧ v.reg degreeSlot=s₁.reg degreeSlot := by
  let u := s₁.base (K:=7)
  unfold base at run;rw [Store.extend_base] at run
  have inside := (routed onSplit).bank_runs (u.extra (K:=2)) run
  unfold wide at inside
  change ((routed onSplit).bank 2).Runs ((u.base (K:=2)).extend (u.extra (K:=2))) _ _ _ at inside
  rw [Store.extend_base] at inside
  have go := ((routed onSplit).bank 2).bank_runs (s₁.extra (K:=7)) inside
  unfold u at go;rw [Store.extend_base] at go
  refine ⟨_,go,rfl,?_,?_⟩
  · intro j
    simp only [high,Store.extend,Fin.addCases_right]
    rfl
  · have eq : degreeSlot=Fin.castAdd 7 (Fin.natAdd Adapter.W (1 : Fin 2)) := rfl
    simp only [eq,Store.extend,Fin.addCases_left,Fin.addCases_right]
    rfl

theorem save_runs (old : Endpoint c m s₁.heap frame epoch fb q w)
    (root_ : s₁.reg (high 1)=c.root) :
    ∃v,(save.code (high 6)).Runs s₁ v 4 s₁.size ∧ v.heap=s₁.heap ∧
      v.reg (high 2)=w ∧ (∀j,j≠2 → v.reg (high j)=s₁.reg (high j)) ∧
      v.reg degreeSlot=s₁.reg degreeSlot := by
  obtain ⟨p,mem,eq,row,rd,ptr⟩ := old.edge
  obtain ⟨base_,hit,addr,_⟩ := (old.archive.index.joint.fleet.slots p mem).ports
  let v := (s₁.put (κ 0) (.ptr (m p).header)).put (high 2) w
  have ev : save.exec s₁=some v := by
    simp [save,ops,Script.exec,Atom.exec,v,Store.put,root_,eq,
      mask_keep _ _ _ _ hit,addr,mask_keep _ _ _ _ rd,ptr]
  refine ⟨v,(save.sound _ ev).1,rfl,?_,?_,?_⟩
  · simp [v,Store.put]
  · intro j hj;simp [v,Store.put,hj]
  · simp [v,Store.put]

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
