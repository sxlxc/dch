module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalRows
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalCrossed
public import DCH.Unified.Merger.DisjointCoreWindow.EditWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay Historical Exchange Set Seeding Filter
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params}

/-- The old archive viewed from one lane. Reverse handles keep their original
joined or payload representation. Only ordinary records correspond to headers. -/
structure Pair (τ : Params) (S T : Finset Point) (G K : Finset Shortcut)
    (ss us : List SiteData) where
  e : EdgeEquality S T G
  f : EdgeEquality S T G
  i : EdgeEquality T S K
  j : EdgeEquality T S K
  strip : Strip e f i j
  range : ∀ z : EdgeEquality S T G, z.point.1 ∈ Icc e.point.1 f.point.1
  reverseRange : ∀ z : EdgeEquality T S K, z.point.1 ∈ Icc e.point.1 f.point.1
  archive : Sites (storedRows (UpperChain S) rfl) (.equality e) (.equality f)
  back : Opposite (K:=K) (storedRows (UpperChain T) rfl) archive.bands
  ordinary : List.Forall₂ (Corresponds τ) (inside archive) ss
  opposite : List.Forall₂ (Corresponds τ) (outside back) us

theorem pair {A B : List Point} {ss us : List SiteData}
    (a : Certified τ A B G ss) (d : Certified τ B A K us)
    (geo : Geometry A.toFinset B.toFinset G K) (cross : Crossed A.toFinset B.toFinset) :
    Nonempty (Pair τ A.toFinset B.toFinset G K ss us) := by
  obtain ⟨ps,front,one⟩ := realize a (Classical.choose d)
  obtain ⟨qs,back,two⟩ := realize d (Classical.choose a)
  obtain ⟨e,f,i,j,w,lo,hi⟩ := cross.frame geo
  have rev := hi
  rw [←w.lo,←w.hi] at rev
  obtain ⟨_,_,s,r,_,fw,bw⟩ := merge geo w.lo w.hi w.width.le
    (ranges geo lo front) (ranges w.flip.toGeometry rev back)
  exact ⟨⟨e,f,i,j,w,lo,hi,s,r,fw.symm ▸ active_rows one,bw.symm ▸ two⟩⟩

def plain (x : Data) (d : Bool) := (x.serial d).filter fun z => z.owner.isNone

def Paired (τ : Params) (A : Inputs) (x : Data) (b : Bool) :=
  Nonempty (Pair τ (A.side (!b)).toFinset (A.side b).toFinset
    (x.family τ b) (x.family τ (!b)) (plain x (!b)) (plain x b))

theorem from_bare {I : Inputs} {H : Finset Point} {x : Data} {u : Name}
    (l : BareLogical x I H u) (b : Bool) :
    ∀ᶠ τ in levels, Paired τ (painted τ I H) x b := by
  filter_upwards [l.geometry,crossed H l.legal] with τ facts cross
  obtain ⟨pad,cert,_⟩ := facts
  have fw := (cert.directions (!b)).archive
  rw [Bool.not_not] at fw
  have rev := (cert.directions b).archive
  refine pair fw rev ⟨?_,?_,fun k m => ((cert.directions b).active k m).2,?_⟩ ?_
  · cases b
    · rw [Finset.union_comm]; exact pad.general
    exact pad.general
  · cases b
    · exact pad.apart.symm
    exact pad.apart
  · intro k m
    have := ((cert.directions (!b)).active k m).2
    rw [Bool.not_not] at this
    exact this
  cases b
  · exact cross.2
  exact cross.1

theorem from_logical {I : Inputs} {H : Finset Point} {x : Data} {u : Name}
    (l : Logical x I H u) (b : Bool) :
    ∀ᶠ τ in levels, Paired τ (painted τ I H) x b := from_bare l.bare b

end DCH.Unified.Merger.DisjointCoreWindow.History
