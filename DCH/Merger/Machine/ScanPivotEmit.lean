module

public import DCH.Merger.Machine.ScanPivotRead
import Mathlib.Tactic

/-! Delivering a selected reference only consumes the pivot returned by the search that created that node. Child answers, packet order and complete publication clock are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open OracleArray ProtectedSearch Cslib.Algorithms.Lean
open scoped Classical
variable {n : ℕ} {c : ProtectedColoring n} {α : Type} {i : ℕ}

open Historical Overlay Publish
variable {S T : Finset Point} {G : Finset Shortcut}
  {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
local notation "W" => sharpWindows S (discretize T G)

open BridgeCode
local notation "End" => SiteEnd S T G
local notation "Reply" => ScanReply EdgeLabels EdgeLabels

def emit (router : Router) {p q : End} {s events} (tree : RecordedEvents W p q s events)
    (left right : PhaseRef) (answers : List Reply) (out : List SourcePacket) (time : ℕ) : Prop :=
  match tree with
  | .stop p q _ => answers=[] ∧ out=(if p.point.1=q.point.1 then [] else [.forward left right]) ∧ time=8
  | @RecordedEvents.selected _ _ _ _ _ st _ _ _ _ f a _ _ _ _ l r =>
    ∃v x y chosen fst snd m n,answers=x++v::y ∧ Returned router f chosen ∧
      emit router l left chosen x fst m ∧ emit router r chosen right y snd n ∧
      out=fst++snd ∧ time=m+n+40
  | @RecordedEvents.inverted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    ∃(v : Reply),∃x y lo hi fst snd m n,answers=x++v::y ∧
      router.cross v.answer.left v.left=some lo ∧ router.cross v.answer.right v.right=some hi ∧
      emit router l left lo x fst m ∧ emit router r hi right y snd n ∧
      out=fst++.reverse (some lo) (some hi)::snd ∧ time=m+n+40

theorem emit_of_deliver {es : List (PhaseEvent S T G)} {r : Router}
    {log : RecordedEvents W p q s es} {left right : PhaseRef}
    {rs : List (ScanReply EdgeLabels EdgeLabels)} {out : List SourcePacket} {time : ℕ}
    (sent : deliver r log left right rs out time) :
    emit r log left right rs out time := by
  induction log generalizing left right rs out time with
  | stop => exact sent
  | selected a _ _ _ _ _ _ l r =>
    obtain ⟨v,x,y,chosen,fst,snd,m,n,answers,hit,front,back,both,clock⟩ := sent
    exact ⟨v,x,y,chosen,fst,snd,m,n,answers,pivot a hit,l front,r back,both,clock⟩
  | inverted _ _ _ _ _ _ l r =>
    obtain ⟨v,x,y,lo,hi,fst,snd,m,n,answers,one,two,front,back,both,clock⟩ := sent
    exact ⟨v,x,y,lo,hi,fst,snd,m,n,answers,one,two,l front,r back,both,clock⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
