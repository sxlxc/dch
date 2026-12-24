module
public import DCH.Unified.Merger.DisjointCoreCreate.CellBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name)
open Filter

def buildCells : Routine R_core 10 := .seq (Bands.pin 8) buildMarked Cell.both

def cellRate := markedRate+(Cell.rate+Cell.rate+1)+913

structure BuiltCells (d : Directory) (I : Inputs) (f : Heap) (t : Bank)
    (x : Data) (u : Name) (h : Heap) (l r : List SiteData) : Prop where
  layout : ∃ s, MarkedState d I f s x u h ∧ Cell.Pair s t x I l r
  cert : ∀ᶠ p in levels, let J := painted p I ∅
    ∀ b : Bool, Certified p (J.side b) (J.side (!b)) (x.family p (!b)) (if b then r else l)
  initial : ∀ b : Bool, ∀ z ∈ (if b then r else l), z.polarity = b ∧ z.owner = none ∧
    siteReserve z ≤ treeRate*(1+z.inner.length)

private theorem combineCells (a b n f m : ℕ) (pos : 1 ≤ n) (sz : m ≤ a*n+f) :
    a*n+1+b*n ≤ (a+b+913)*n ∧ max (a*n+f) (m+912*n) ≤ (a+b+913)*n+f := by
  simp only [Nat.add_mul];omega

theorem buildCells_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h l r, buildCells.Runs s t (cellRate*volume I) (cellRate*volume I+f.keys.card) ∧
      BuiltCells d I f t x u h l r := by
  obtain ⟨y,x,u,h,one,m⟩ := buildMarked_runs d I s f a b legal heap ds left right
  obtain ⟨t,l,r,two,pair⟩ := Cell.both_runs m
  obtain ⟨_,fa,fb,_⟩ := pair.rows
  have pos : 1 ≤ volume I := by unfold volume;omega
  have bound := combineCells markedRate (Cell.rate+Cell.rate+1) _ _ _ pos one.output_size
  refine ⟨t,x,u,h,l,r,(Routine.seq_runs _ one two).mono
    bound.1
    bound.2,⟨_,m,pair⟩,?_,?_⟩
  · filter_upwards [fa.certified m,fb.certified m] with p a b
    intro J d
    cases d
    · exact a
    exact b
  obtain ⟨_,_,_,_,i,_⟩ := fa.trace
  obtain ⟨_,_,_,_,j,_⟩ := fb.trace
  intro d
  cases d
  · exact i.clean
  exact j.clean

end DCH.Unified.Merger.DisjointCoreCreate
