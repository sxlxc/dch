module

public import DCH.Merger.Machine.ScanPivotSources
import Mathlib.Tactic

/-! Run every selected, inverted and suspended query on linked records. The first clock covers the existing splitter work and the second covers construction of child search trees from their ordered candidate streams. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value



def overhead {p q : End} {s events} (tree : RecordedEvents W p q s events) : ℕ :=
  match tree with
  | .stop .. => 0
  | @RecordedEvents.selected _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ l r =>
    prepare a.left+prepare a.right+overhead l+overhead r
  | @RecordedEvents.inverted _ _ _ _ _ _ _ _ _ _ _ a e g _ l r =>
    prepare (trimSlice .high e.point.1 a.left).1+prepare (trimSlice .low g.point.1 a.right).1+
      overhead l+overhead r

def Events (r : Router) {p q : End} {s events} (tree : RecordedEvents W p q s events)
    (ptr : Root S) (left right : PhaseRef) (replies : List Reply) (out : List SourcePacket)
    (work send setup : ℕ) : Prop :=
  match tree with
  | .stop p q s =>
    replies=[] ∧ send=8 ∧ setup=0 ∧
      ((p.point.1=q.point.1 ∧ work=0 ∧ out=[]) ∨
      ∃(f : PayloadQuery s p q) (a : PayloadPause f),∃next,
        Tested ptr p.redExit q.blueExit work (.pause next) ∧ Stored r a.saved next ∧
        out=[.forward left right])
  | @RecordedEvents.selected _ _ _ _ _ _ p q _ _ f a _ _ _ _ l h =>
    ∃v x y chosen fst snd m n i j lptr rptr u w k t,
      replies=x++v::y ∧
      Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row (some chosen))) ∧
      Assemble r (.fresh a.left) lptr u ∧ Assemble r (.fresh a.right) rptr w ∧
      Events r l lptr left chosen x fst m i k ∧ Events r h rptr chosen right y snd n j t ∧
      out=fst++snd ∧ work=m+n+f.answer.2 ∧ send=i+j+40 ∧ setup=u+w+k+t
  | @RecordedEvents.inverted _ _ _ _ _ _ p q _ _ f a e g _ l h =>
    ∃(v : Reply),∃x y lo hi fst snd m n i j lptr rptr u w k t tag,
      replies=x++v::y ∧
      Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row tag)) ∧
      r.cross v.answer.left v.left=some lo ∧ r.cross v.answer.right v.right=some hi ∧
      Assemble r (.fresh (trimSlice .high e.point.1 a.left).1) lptr u ∧
      Assemble r (.fresh (trimSlice .low g.point.1 a.right).1) rptr w ∧
      Events r l lptr left lo x fst m i k ∧ Events r h rptr hi right y snd n j t ∧
      out=fst++.reverse (some lo) (some hi)::snd ∧
      work=m+n+f.answer.2+(trimSlice .high e.point.1 a.left).2+(trimSlice .low g.point.1 a.right).2 ∧
      send=i+j+40 ∧ setup=u+w+k+t

variable {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {rs : List (ScanReply EdgeLabels EdgeLabels)} {out : List SourcePacket} {ptr : Root S}
  {bands : List (StoredBand S T G)} {work send : ℕ}

theorem perform (held : Stored route s ptr) (plan : log.Output bands work)
    (sent : emit route log left right rs out send) :
    ∃setup,Events route log ptr left right rs out work send setup ∧ setup≤overhead log := by
  induction log generalizing ptr bands work send left right rs out with
  | stop p q s =>
    obtain ⟨rfl,rfl,rfl⟩ := sent
    refine ⟨0,⟨rfl,rfl,rfl,?_⟩,le_rfl⟩
    rcases plan with ⟨eq,_,rfl⟩|⟨f,a,ord,_,_,rfl⟩
    · exact .inl ⟨eq,rfl,ite_eq_left eq⟩
    · obtain ⟨next,run,saved,_⟩ := held.suspend a
      exact .inr ⟨f,a,next,tested run,saved,ite_eq_right ord.1.ne⟩
  | selected a _ _ _ _ _ _ l r =>
    obtain ⟨_,_,m,n,front,back,_,rfl⟩ := plan
    obtain ⟨v,x,y,chosen,fst,snd,i,j,eq,found,first,last,rfl,rfl⟩ := sent
    obtain ⟨lptr,u,one,ls,fee⟩ := assemble route a.left
    obtain ⟨rptr,w,two,rs,fee'⟩ := assemble route a.right
    obtain ⟨k,go,paid⟩ := l ls front first
    obtain ⟨t,rest,paid'⟩ := r rs back last
    exact ⟨_,⟨v,x,y,chosen,fst,snd,m,n,i,j,lptr,rptr,u,w,k,t,eq,held.selection a found,
      one,two,go,rest,rfl,rfl,rfl,rfl⟩,by rw [overhead];omega⟩
  | inverted a e g _ _ _ l r =>
    obtain ⟨_,_,m,n,front,back,_,rfl⟩ := plan
    obtain ⟨v,x,y,lo,hi,fst,snd,i,j,eq,le,re,first,last,rfl,rfl⟩ := sent
    obtain ⟨lptr,u,one,ls,fee⟩ := assemble route (trimSlice .high e.point.1 a.left).1
    obtain ⟨rptr,w,two,rs,fee'⟩ := assemble route (trimSlice .low g.point.1 a.right).1
    obtain ⟨tag,read⟩ := held.inversion a
    obtain ⟨k,go,paid⟩ := l ls front first
    obtain ⟨t,rest,paid'⟩ := r rs back last
    exact ⟨_,⟨v,x,y,lo,hi,fst,snd,m,n,i,j,lptr,rptr,u,w,k,t,tag,eq,read,le,re,
      one,two,go,rest,rfl,rfl,rfl,rfl⟩,by rw [overhead];omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
