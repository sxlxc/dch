module

public import DCH.Hull.ChartSlotArchiveTagged
public import DCH.Hull.ChartSlotGroveEntry
public import DCH.Hull.ChartSlotCarryImage
import Mathlib.Tactic

/-! A historical promotion satisfies the ordinary carry contract with a stronger statement for old directories. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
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


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

open Buckets (Config)
variable {c : Config}


def carryInput (v : Tagged hs hp j) (past : Archived rep j) (fixed : JoinDelete.Physical.Directory) :
    Shape j := fun d db m H => d=fixed ∧ ArchivedForest v past d db m H

def carryOutput (v : Tagged hs hp j) (past : Archived rep j) (p : Point)
    (big : 256≤j) (room : v.data.count+1≤2^(j+1)) (fresh_ : p∉v.data.live)
    (fixed : JoinDelete.Physical.Directory) : Shape j := fun d db m H =>
  ArchivedForest (v.add p big room fresh_).ret (after v past p big room fresh_) d db m H ∧
  ∀i∈v.data.frame.epoch.head.ranks.flatten,∀q∈(past i).lines,d.base q=fixed.base q

set_option maxRecDepth 4096 in
theorem carries (d : JoinDelete.Physical.Directory) (new_ : Fresh v past p) (big room fresh_) :
    Carries v p big room fresh_ (carryInput v past d) (carryOutput v past p big room fresh_ d) := by
  intro dir db ids m w frame H mate c checked s wait eq dis cards x y arg handle active
  obtain ⟨identity,prior⟩ := checked
  subst dir
  let start : Host 24 := Store.base (K:=9) s
  obtain ⟨u,run,ok,xx,yy⟩ := wake_runs start wait eq dis p x y
  let a : Panel := u.extend (Store.extra (R:=26) (K:=9) s)
  have back : panel a=u := by
    have same : (panel a).reg=u.reg := by funext i;fin_cases i <;> rfl
    exact congrArg (fun regs => (⟨regs,u.heap⟩ : Host 24)) same
  have first : Occupied v d db ids (panel a) m w frame H mate := back.symm ▸ ok
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,spared,picked,commands,more,fresh,covered,held,one,old⟩ :=
    Historical.packed_tagged_fresh v p big room fresh_ prior new_ a first xx yy arg handle active
  have bank := wake.bank_runs (Store.extra (R:=26) (K:=9) s) run
  unfold start at bank
  rw [Store.extend_base] at bank
  have both := Routine.seq_runs 0 bank go
  have keep (q) (hq : q∈v.data.live) := old c q (fun same => fresh_ (same ▸ hq)) (cards q hq)
  have all_ : ∀q∈(v.add p big room fresh_).ret.data.live,Paired c K z next d' q := by
    intro q hq
    have cells : (v.add p big room fresh_).ret.data.live=Insert.insert p v.data.live :=
      (v.data.frame.add p big room fresh_).geometry
    rw [cells] at hq
    rcases Finset.mem_insert.mp hq with rfl|mem
    · exact one
    · exact (keep q mem).2
  refine ⟨t,k,z,K,next,d',e,js,both.mono (by omega) ?_,finish,spared,picked,commands,more,fresh,
    fun q hq => (keep q hq).1,⟨covered,?_⟩,all_,?_⟩
  · have size := run.output_size
    change a.size≤s.size at size
    change max s.size (a.size+_+_)≤_
    omega
  · intro i hi q hq
    obtain ⟨_,_,_,_,tree⟩ := prior.2 _ hi
    exact held _ (fun e => new_ i hi (e ▸ hq)) (tree.base hq)
  · intro change mem
    have safe := added_safe v p big room fresh_ ok.state change mem
    exact ⟨safe,fun q hq => (all_ q (safe.old q hq)).tagged,
      fun q hq => (all_ q (safe.new_ q hq)).tagged⟩



end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
