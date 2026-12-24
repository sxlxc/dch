module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverFeed
import Mathlib.Tactic

/-! Feed a physical source segment directly into the ordinary tower constructor and pay for the concrete layout and its dynamic credit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Direct.Junction.Ordinary
open Historical

structure Install (h : Storage) (xs : List ℕ) (k : Storage) (ix : Ordinary.Index)
    (root : Word) (fee : ℕ) where
  readCost : ℕ
  writeCost : ℕ
  tower : Feed h xs.head? xs.getLast? ix.tree xs.length readCost
  seq : Dynamic.items ix.tree=xs.map Ptr.cell
  closed : ix=Ordinary.close ix.tree
  nodes : Made xs h (.rise ix.tree) k root writeCost
  paid : fee=readCost+writeCost

theorem install_closed (seg : Segment h xs) :
    ∃k root fee,Nonempty (Install h xs k (Ordinary.close (growTower xs).1) root fee) ∧
      fee+Dynamic.bank (growTower xs).1≤103*xs.length+4 ∧ k.keys.card≤h.keys.card+4*xs.length := by
  obtain ⟨_,line⟩ := seg.forward
  obtain ⟨order,cost⟩ := feed_bound xs
  have rows : Dynamic.values false (growTower xs).1=xs.map Ptr.cell :=
    (values_zero false _).trans order
  have cover : Covers xs (Dynamic.values false (growTower xs).1) := by
    rw [rows]
    intro p hp
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hp
    exact mem
  obtain ⟨k,w,t,layout,bill⟩ := rise seg _ cover
  rw [rows,List.length_map] at bill
  have volume := layout.run.rows
  refine ⟨k,w,_,⟨⟨_,t,feed_all line seg.unique,order,rfl,layout,rfl⟩⟩,?_,?_⟩
  · omega
  omega

theorem install (seg : Segment h xs) :
    ∃k ix root fee,Nonempty (Install h xs k ix root fee) ∧
      fee+Dynamic.bank ix.tree≤103*xs.length+4 ∧ k.keys.card≤h.keys.card+4*xs.length := by
  obtain ⟨k,root,fee,installed,paid,space⟩ := install_closed seg
  exact ⟨k,_,root,fee,installed,paid,space⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
