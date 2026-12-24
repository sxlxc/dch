module

public import DCH.Merger.Machine.ScanPivotDynamicFrame
import Mathlib.Tactic

/-! Transfer the whole ordered reverse block sequence, preserving descriptor identity and saved work. The reverse blank-slab certificate excludes every block that could intersect the source edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open Exchange ReverseWing BridgeCode.Capture
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X} {z : Model U d X}
  {v : SpliceView} {lo hi : Point} {dir : Bool} {handle k : ℕ}
  {reuse : Point → Option ℕ} {ans : CallResult (Model U d X)}
  {S T : Finset Point} {G H : Finset Shortcut} {book : List Descriptor}
  {a b : SiteEnd (I.side d).toFinset S G} {p q : SiteEnd (U.side d).toFinset T H}
  {old : HeldSites w.other a b} {next : HeldSites z.other p q}

open Historical.Preserves
variable {before : List (HeldSegment S G w.other)} {later : List (HeldSegment T H z.other)}
  {oldCuts : List CutGuard}

def Far (lo hi : Point) (a : HeldSegment S G w.other) :=
  ∃dir,OnWing (d:=dir) (l:=lo) (r:=hi) a.a.point.1 ∧
    OnWing (d:=dir) (l:=lo) (r:=hi) a.b.point.1

theorem blocks (frame : AddressFrame w v.old z) (after : z.Valid)
    (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (off : ∀a∈before,Far lo hi a)
    (same : later.map heldCode=before.map heldCode)
    (resident : Anchored w.source.heap (layout w d) w.other (flattened before) book k) :
    Anchored z.source.heap (layout z d) z.other (flattened later) book k := by
  induction before generalizing k book later with
  | nil =>
    cases later with
    | nil => cases resident; exact .nil
    | cons => contradiction
  | cons m ms ih =>
    rw [flattened,List.flatMap_cons] at resident
    obtain ⟨a,b,i,j,one,two,rfl,rfl⟩ := resident.separate
    cases later with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have next_ := ih (fun x member => off x (List.mem_cons_of_mem _ member)) tail two
      have token_ : tokens n.cells=tokens m.cells := congrArg (fun t => t.2.2) head
      obtain ⟨dir,low,high⟩ := off m List.mem_cons_self
      have side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir :=
        ⟨edit,left,right⟩
      exact Anchored.append (Book.on_wing (old:=m.cells) (next:=n.cells) frame after side low high token_ one) next_

theorem off {g : Finset Shortcut}
    {a b : SiteEnd S (I.side d).toFinset g} {table : CandidateTable S}
    (blank : SourceFace.Blank v (I.side d).toFinset (U.side d).toFinset g oldCuts lo hi)
    (cuts : ∀h∈g,h.Local (upperClosure S) (upperClosure (I.side d).toFinset))
    (sites : Sites table a b) (prior : Opposite (K:=G) w.other sites.bands) :
    ∀m∈prior.blocks,Far lo hi m := by
  induction sites with
  | done =>
    cases prior
    simp [Opposite.blocks]
  | step c tail ih =>
    cases c with
    | forward =>
      cases prior with
      | forward _ _ rest => exact ih rest
    | reverse e f width neg =>
      cases prior with
      | reverse _ _ a b left right cells rest =>
        intro m mem
        rcases List.mem_cons.mp mem with rfl|later_
        · obtain ⟨dir,one,two⟩ := blank.where_kept cuts e f width neg a b left right
          exact ⟨dir,one.onWing,two.onWing⟩
        · exact ih rest _ later_

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
