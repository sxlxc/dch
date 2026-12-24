module

public import DCH.Merger.InitialSpacing
import Mathlib.Tactic

/-! The output descriptors of Weave interpret the same cells as
the two passes of Replace. No re-search or re-seeding is performed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

open OracleArray TreeSplitter
variable {cs : List (PointCertificate S T G)} {arr last : ColumnArray (UpperChain S)}
  {work energy : ℕ} {s : Sites table (.equality e) (.equality f)}

theorem Load.reserve (run : Load table cs arr ps last work energy) :
    credit (records ps)=energy := by
  induction run with
  | done => rfl
  | step _ _ _ _ _ ih =>
    simp only [records,List.flatMap_cons,credit_append,credit_stored]
    rw [←ih]
    rfl

theorem Load.original (run : Load table cs arr ps last work energy) :
    (records ps).map Record.active=records ps := by
  induction run with
  | done => rfl
  | step _ _ _ keep _ ih =>
    simp only [records,List.flatMap_cons,List.map_append,keep.active] at *
    rw [ih]

structure Prepared (e f : X) (ps : List (HeldSegment T G table)) (qs : List (HeldSegment S K other))
    (a b : ℕ) where
  front : Sites table (.equality e) (.equality f)
  back : Opposite (K:=K) other front.bands
  initial : Exchange.Ready front back
  retained : inside front=records ps
  held : outside back=records qs
  one : front.energy=a
  two : back.energy=b

variable {ds : List (PointCertificate T S K)} {arr' last' : ColumnArray (UpperChain T)}
    {work' energy' : ℕ}

theorem prepare (fw : Load table cs arr ps last work energy)
    (bw : Load other ds arr' qs last' work' energy')
    (cols : ps.map columns=realBands (UpperChain S) (UpperChain T))
    (rev : qs.map columns=realBands (UpperChain T) (UpperChain S))
    (first : Each cs) (second : Each ds) (w : Strip e f x y)
    (range : ∀ k : X,k.point.1∈Icc e.point.1 f.point.1)
    (otherRange : ∀ k : Y,k.point.1∈Icc e.point.1 f.point.1) :
    ∃ runs bill, Weave ps qs runs bill ∧ Nonempty (Prepared e f ps qs energy energy') := by
  have swapped : ∀ k : Y,k.point.1∈Icc x.point.1 y.point.1 := by rw [w.lo,w.hi]; exact otherRange
  have p := pending w.toGeometry range cols fw.ordinary_tokens
  have q := pending w.flip.toGeometry swapped rev bw.ordinary_tokens
  obtain ⟨runs,bill,s,r,exec,one,two⟩ := assemble w.toGeometry w.lo w.hi w.width.le p q
  obtain ⟨t,u,sw⟩ := Exchange.turn w.toGeometry s r w.lo w.hi
  have saved : inside t=records qs := by rw [sw.forward,two,bw.original]
  have fore := spacing fw one w range cols first
  have aft := spacing bw saved w.flip swapped rev second
  have ok : Exchange.Ready s r :=
    ⟨⟨e,f,x,y,rfl,rfl,w,range,otherRange⟩,fore,(w.flip.spacing r sw.selections.1).mp aft⟩
  refine ⟨runs,bill,exec,⟨s,r,ok,one,two,?_,?_⟩⟩
  · rw [←credit_inside,one,fw.reserve]
  · rw [←credit_outside,two,bw.reserve]

end Seeding

end DCH.Merger
