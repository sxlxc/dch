module

public import DCH.Merger.Machine.ScanPivotDynamicAnchorStep
import Mathlib.Tactic

/-! Move an entire untouched wing by its existing links, detach one old anchor, and insert the checked list produced by the anchor call. Both directions use this same operation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Ordinary Dynamic Reestablish ReverseWing
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X} {z : Model U d X}
  {v : SpliceView} {T : Finset Point} {G : Finset Shortcut}
  {a b : SiteEnd (I.side d).toFinset T G} {p q : SiteEnd (U.side d).toFinset T G}
  {lo hi : Point} {dir : Bool} {patch : Corrections}
  {record : Descriptor} {before : ℕ} {cell : HeldCell w.other a b}
  {ready : HeldSites z.other p q} {time : ℕ}
  {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}

open ReversePatch
variable {old : HeldSites w.other a b}
  {book : List Descriptor} {tape_ : ReversePatch.Tape}
local notation "Old" => SiteEnd (List.toFinset (Inputs.side I d)) T G
local notation "New" => SiteEnd (List.toFinset (Inputs.side U d)) T G

inductive WingStep (patch : Corrections) (w : Model I d X) (z : Model U d X) :
    Bool → {a b : Old} → HeldSites w.other a b → {p q : New} → HeldSites z.other p q →
    List Descriptor → ℕ → List Descriptor → ℕ → ℕ → Prop
  | left {a m b : Old} {p u q : New} (head : HeldSites w.other a m) (c : HeldCell w.other m b)
      (front : HeldSites z.other p u) (result : HeldSites z.other u q)
      {base out rec_ i j k n}
      (step : AnchorStep patch z.source.heap z.loc (layout z d) z.other rec_ j result out k n) :
      WingStep patch w z false (head.append (.step c (.done _))) (front.append result)
        (base++[rec_]) (i+(j+0)) (base++out) (k+4) (i+n)
  | right {a m b : Old} {p u q : New} (c : HeldCell w.other a m) (tail : HeldSites w.other m b)
      (result : HeldSites z.other p u) (back : HeldSites z.other u q)
      {base out rec_ i j k n}
      (step : AnchorStep patch z.source.heap z.loc (layout z d) z.other rec_ j result out k n) :
      WingStep patch w z true (.step c tail) (result.append back)
        (rec_::base) (j+i) (out++base) (k+4) (n+i)

theorem carry_checked (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (after : z.Valid) (frame : AddressFrame w v.old z)
    (first : OnWing (l:=lo) (r:=hi) (d:=dir) a.point.1)
    (last : OnWing (l:=lo) (r:=hi) (d:=dir) b.point.1)
    (same : tokens ready=tokens old)
    (held : Checked w.source.heap (layout w d) old book before) :
    Checked z.source.heap (layout z d) ready book before := by
  refine ⟨Ordinary.Book.on_wing frame after side first last same held.stored,?_⟩
  rw [keys_of_cells,same,←keys_of_cells]
  exact held.tags

theorem wing_step (side : ReverseWing v (I.side d).toFinset (U.side d).toFinset lo hi dir)
    (prior : w.Valid) (after : z.Valid)
    (frame : AddressFrame w v.old z) (cache : Reflects w v.old z patch)
    (first : OnWing (l:=lo) (r:=hi) (d:=dir) a.point.1)
    (last : OnWing (l:=lo) (r:=hi) (d:=dir) b.point.1)
    (low : (signal a).crossing=(signal p).crossing)
    (high : (signal b).crossing=(signal q).crossing)
    (held : Checked w.source.heap (layout w d) old book before)
    (trace : Spine.WingOutput v finger dir old ready time tape_) :
    ∃out k n,WingStep patch w z dir old ready book before out k n ∧
      Checked z.source.heap (layout z d) ready out n ∧ k+n≤before+20068*time := by
  cases trace with
  | left head c front result same go =>
    unfold Checked at held
    rw [Exchange.stored_append] at held
    obtain ⟨_,_,_,_,base,one,rfl,rfl⟩ := held.detach
    have mid := c.order.1.le.trans last
    have kept := carry_checked side after frame first mid same base
    obtain ⟨root,tags⟩ := one
    cases root with
    | cons old tail =>
      cases tail
      cases tags with
      | cons tag _ =>
        obtain ⟨_,_,_,ran,issued,bill⟩ := anchor_step side prior after frame cache mid last
          (by rw [AtEdge,AtEdge,at_tail same low,high];exact id) old tag go
        exact ⟨_,_,_,.left head c front result ran,paste kept issued,by omega⟩
  | right c tail result back same go =>
    have mid := first.trans c.order.1.le
    obtain ⟨roots,tags⟩ := held
    cases roots with
    | cons old later =>
      cases tags with
      | cons tag next =>
        have kept := carry_checked side after frame mid last same ⟨later,next⟩
        obtain ⟨_,_,_,ran,issued,bill⟩ := anchor_step side prior after frame cache first mid
          (by rw [AtEdge,AtEdge,low,at_head same high];exact id) old tag go
        exact ⟨_,_,_,.right c tail result back ran,paste issued kept,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
