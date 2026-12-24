module

public import DCH.Hull.ChartGroupWriterGone
import Mathlib.Tactic

/-! Allocate a physical comparison row with the four fields expected by the page key reader. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic.RecordKeys.Physical (ends)
open PageKeyMachine (PointAt KeyAt CutAt)
open BTree.Addressed.DirectoryMachine (row)
variable {x y : Key} {leaf : Sentinels.Symbolic.Leaf} {f : Fin 6 → Word}

def Boundary (c : Config) (m : Rows 6) (fb : Row) (w : Word) (leaf : Sentinels.Symbolic.Leaf) :=
  ∃a,w=.ptr a ∧ SideAt fb c.tag m a (.key (Key.named c.tag leaf))

theorem Boundary.more (q : Boundary c m fb w leaf) (ext : Preserves m k) :
    Boundary c k fb w leaf := by
  obtain ⟨a,rfl,data⟩ := q
  exact ⟨a,rfl,data.mono ext⟩

theorem Boundary.kept (q : Boundary c (mask m A) fb w leaf) (ext : Preserves m k) :
    Boundary c (mask k A) fb w leaf := by
  obtain ⟨a,rfl,data⟩ := q
  exact ⟨a,rfl,data.mono (restrict A ext)⟩

theorem push_four (s : Work) (space : Buffer A s m frame) :
    ∃t k i,push.Runs s t 17 (s.size+1) ∧ Buffer A t k frame ∧ Preserves m k ∧ t.reg 7=.ptr i ∧
      (Arena.project (mask k A)).lookup i=some (row (s.reg 0) (s.reg 1) (s.reg 2) (s.reg 3)) ∧
      (∀r,r≠7 → r≠15 → t.reg r=s.reg r) := by
  obtain ⟨t,k,i,v,run,room,ext,ptr,rd,data,keep⟩ := protected_push s space
  refine ⟨t,k,i,run,room,ext,ptr,?_,keep⟩
  rw [Arena.project_lookup,rd,Option.map_some,Option.some.injEq]
  funext j
  fin_cases j
  · exact data 0
  · exact data 1
  · exact data 2
  · exact data 3

theorem project_more (ext : Preserves m k) :
    PageEditMachine.Kept (Arena.project m) (Arena.project k) := by
  intro i r read
  rw [Arena.project_lookup] at read ⊢
  obtain ⟨v,rd,eq⟩ := Option.map_eq_some_iff.mp read
  rw [ext i v rd];simpa using eq

theorem point_more {r : Row} (q : PointAt (Arena.project m) i r) (ext : Preserves m k) :
    PointAt (Arena.project k) i r := by
  obtain ⟨v,rd,coord⟩ := q
  exact ⟨_,project_more ext _ _ rd,coord⟩

theorem key_more (q : KeyAt (Arena.project m) fb i x) (ext : Preserves m k) :
    KeyAt (Arena.project k) fb i x := by
  obtain ⟨l,r,rd,left,right⟩ := q
  exact ⟨_,_,project_more ext _ _ rd,point_more left ext,point_more right ext⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
