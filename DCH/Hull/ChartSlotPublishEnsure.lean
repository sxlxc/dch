module

public import DCH.Hull.ChartSlotPublishSetup
import Mathlib.Tactic

/-! A null upper handle selects the five initial allocations. Later calls reuse the existing constant cuts. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}

variable {g : Rows 6} {K : Rows 9} {next : ℕ → ℕ} {s t : Desk}
abbrev FallbackRow := IntervalTree.Sentinels.Symbolic.RecordKeys.Row

def Cuts (c : Config) (H : Rows 9) (w : Rows 6) (mate : ℕ → ℕ) (s : Desk) :
    Option FallbackRow → Prop
  | none => H=∅ ∧ w=∅ ∧ s.reg 35=.nil
  | some r => ∃g,StaticRows g H w mate ∧ Bookends c g r s

def ensureRow (c : Config) (p : Point) (r : Option FallbackRow) :=
  r.getD (IntervalTree.Sentinels.Symbolic.RecordKeys.Row.ofPoint c.tag p)

def clearTemp : Note := assign (.clear 34)
def needsCuts : Comparison 37 := .equal 35 34
def ensureCuts : Code37 := .seq 0 (clearTemp.code 0) (.branch needsCuts setupCuts (.skip 37 6))

variable {r : Option FallbackRow}

theorem ensureCuts_runs (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) (cuts : Cuts c H w mate s r)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) (arg : s.reg 32=exponent c p) :
    ∃t k,ensureCuts.Runs s t 185 (s.size+5) ∧ Arguments s t ∧
      Waiting v d db ids (handles (ports t)) m k H mate ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Preserves w k ∧
      Cuts c H k mate t (some (ensureRow c p r)) := by
  let a := s.put 34 .nil
  have begin_ := (clearTemp.sound 0 (show clearTemp.exec s=some a from rfl)).1
  cases r with
  | none =>
    obtain ⟨rfl,rfl,nil⟩ := cuts
    have yes : needsCuts.target a=some true := by simp [needsCuts,Comparison.target,a,Store.put,nil]
    obtain ⟨t,k,run,params,ok,heap,sep,fixed,ends⟩ := setupCuts_runs (p:=p) (c:=c) a wait eq dis x y arg
    have full := Routine.seq_runs 0 begin_ (Routine.branch_runs (Q:=.skip 37 6) yes run)
    refine ⟨t,k,full.mono le_rfl ?_,⟨params.x,params.y,params.arg,params.line⟩,ok,heap,sep,?_,k,fixed,ends⟩
    · change max s.size (max s.size (s.size+5))≤_
      omega
    · intro i u rd; simp at rd
  | some r =>
    obtain ⟨g,fixed,ends⟩ := cuts
    obtain ⟨i,ptr,_⟩ := ends.top
    have no : needsCuts.target a=some false := by simp [needsCuts,Comparison.target,a,Store.put,ptr]
    have full := Routine.seq_runs 0 begin_ (Routine.branch_runs (P:=setupCuts) no (Routine.skip_runs a))
    refine ⟨a,w,full.mono (by decide) ?_,⟨rfl,rfl,rfl,rfl⟩,wait,eq,dis,fun _ _ h => h,g,fixed,?_⟩
    · change max s.size (max s.size s.size)≤_
      omega
    · exact ends.change rfl rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
