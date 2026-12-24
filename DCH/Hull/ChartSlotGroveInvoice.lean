module

public import DCH.Hull.ChartSlotGroveReturns
public import DCH.Merger.Machine.ScanPivotNativeTrimCall
import Mathlib.Tactic

/-! Charge a returned packet using the actual suspended path. Skips at each ordinary merger lie in the unchosen sibling and the extractor has no opposing side. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open JoinDelete.ReplyPath
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

theorem Layer.skipped {v : Layer hs ranks d p H} {xs bad : List Point}
    (bill : Receipt v.before v.side p xs bad) :
    bad.Nodup ∧ (∀q∈bad,q∈v.other.lines) ∧ bad.length+v.chosen.lines.card≤v.lines.card := by
  have other : v.before.side (!v.side)=UpperChain v.other.lines := by
    rw [←v.ordered]
    cases v.side <;> rfl
  have sub (q : Point) (hq : q∈bad) : q∈v.other.lines :=
    upperVertices_subset _ (mem_upperChain.mp (other ▸ bill.bound.2.1 hq))
  have le : bad.toFinset⊆v.other.lines := fun _ hit => sub _ (List.mem_toFinset.mp hit)
  have dis : Disjoint v.chosen.lines v.other.lines := by
    unfold Layer.chosen Layer.other
    cases v.side
    · exact v.apart
    · exact v.apart.symm
  refine ⟨bill.bound.1,sub,?_⟩
  rw [←v.sides,Finset.card_union_of_disjoint dis,←List.toFinset_card_of_nodup bill.bound.1,Nat.add_comm]
  exact Nat.add_le_add_left (Finset.card_le_card le) _

theorem no_upper_skips {xs bad : List Point}
    (bill : Receipt (SingletonEdit.Upper.side S) false p xs bad) : bad=[] := by
  have limit := bill.limit
  change bad.length≤(UpperChain ∅).length at limit
  rw [SingletonEdit.Upper.empty,List.length_nil] at limit
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero limit)

theorem Destination.reply (e : Destination hs ranks d p K) :
    e.report=packet e.scene.lines p := by
  have only : e.scene.chosen.lines={p} := by
    have one := e.scene.single e.terminal
    unfold Layer.chosen
    cases h : e.scene.side <;> rw [h] at one <;> exact one
  have empty : packet e.scene.chosen.lines p=[] := by
    rw [only]
    simp only [packet,JoinDelete.ReplyPath.reply,JoinDelete.newlyVisible,Finset.erase_singleton,
      SingletonEdit.Upper.empty,List.filter_nil]
  have eq := e.scene.lower.2.1
  rw [empty] at eq
  change e.scene.before.report (e.scene.before.replace e.scene.side p [])=_
  rw [eq]
  exact e.scene.lower.2.2.2.2

theorem Replaced.reserve (res : Replaced hs ranks d p H node x n s t L e S) :
    e.report.length+1≤S.card ∧ ∃xs : List (Finset Point),xs.length=n ∧
      Pending p xs S e.scene.lines ∧
      (45*n+1092*e.report.length+2053)+1024*remaining p (e.scene.lines::xs)+
        4000*volume p xs+2000*e.report.length≤1024*balance (e.scene.lines::xs) := by
  obtain ⟨_,done_⟩ := res.run
  obtain ⟨xs,len,path⟩ := (res.trace.stack done_).charges e.scene.hit
  obtain ⟨hit,sub,depth,eq⟩ := path.charges
  rw [e.reply]
  refine ⟨(reply_size hit).trans (Finset.card_le_card sub),xs,len,path,?_⟩
  have used := JoinDelete.ReplyPath.release hit
  change _+1024*(credit (e.scene.lines.erase p)+remaining p xs)+_+_≤
    1024*(credit e.scene.lines+balance xs)
  unfold packet
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
