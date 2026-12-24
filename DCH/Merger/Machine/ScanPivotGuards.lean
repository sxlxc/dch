module

public import DCH.Merger.Machine.ScanPivotTrims
import Mathlib.Tactic

/-! Use the endpoint headers in the actual prepared event tree. The same splitter and publication clocks include all reads from the installed headers. -/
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


namespace Guards

/-- The only nonconstant child setup left is between two selected
endpoints. Both children of an inversion have an open guard. -/
def overhead {p q : End} {s events} (tree : RecordedEvents W p q s events) : ℕ :=
  match tree with
  | .stop .. => 0
  | @RecordedEvents.selected _ _ _ _ _ _ p q _ _ _ a c _ _ _ l r =>
    price p (.selected c) a.left+price (.selected c) q a.right+overhead l+overhead r
  | @RecordedEvents.inverted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    1+1+overhead l+overhead r

theorem improves {p q : End} {s events} (log : RecordedEvents W p q s events) :
    overhead log ≤ Pivot.overhead log := by
  induction log with
  | stop => exact le_rfl
  | @selected _ p q _ _ _ a c _ _ _ _ _ l r =>
    rw [overhead,Pivot.overhead]
    have first := price_le p (.selected c) a.left
    have last := price_le (.selected c) q a.right
    omega
  | inverted _ _ _ _ _ _ l r =>
    rw [overhead,Pivot.overhead]
    unfold prepare
    omega

def Events (r : Router) {p q : End} {s events} (tree : RecordedEvents W p q s events)
    (ptr : Root S) (left right : PhaseRef) (replies : List Reply) (out : List SourcePacket)
    (work send setup : ℕ) : Prop :=
  match tree with
  | .stop p q s =>
    replies=[] ∧ send=8 ∧ setup=0 ∧
      ((p.point.1=q.point.1 ∧ work=0 ∧ out=[]) ∨
      ∃(f : PayloadQuery s p q) (a : PayloadPause f),∃next,
        Tested ptr p.redExit q.blueExit work (.pause next) ∧ Held r p q a.saved next ∧
        out=[.forward left right])
  | @RecordedEvents.selected _ _ _ _ _ s p q _ _ f a c _ _ _ l h =>
    ∃v x y chosen fst snd m n i j lptr rptr u w k t,
      replies=x++v::y ∧
      Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row (some chosen))) ∧
      records r a.left=(records r s.rows).take (a.rank+1) ∧
      records r a.right=(records r s.rows).drop a.rank ∧
      Mount r p (.selected c) a.left lptr u ∧ Mount r (.selected c) q a.right rptr w ∧
      Events r l lptr left chosen x fst m i k ∧ Events r h rptr chosen right y snd n j t ∧
      out=fst++snd ∧ work=m+n+f.answer.2 ∧ send=i+j+40 ∧ setup=u+w+k+t
  | @RecordedEvents.inverted _ _ _ _ _ s p q _ _ f a e g _ l h =>
    ∃(v : Reply),∃x y lo hi fst snd m n i j lptr rptr u w k t tag,
      replies=x++v::y ∧
      Tested ptr p.redExit q.blueExit f.answer.2 (.found (.real a.row tag)) ∧
      r.cross v.answer.left v.left=some lo ∧ r.cross v.answer.right v.right=some hi ∧
      Trim .high e.point.1 ((records r s.rows).take (a.rank+1))
        (records r (trimSlice .high e.point.1 a.left).1) (trimSlice .high e.point.1 a.left).2 ∧
      Trim .low g.point.1 ((records r s.rows).drop a.rank)
        (records r (trimSlice .low g.point.1 a.right).1) (trimSlice .low g.point.1 a.right).2 ∧
      Mount r p (.equality e) (trimSlice .high e.point.1 a.left).1 lptr u ∧
      Mount r (.equality g) q (trimSlice .low g.point.1 a.right).1 rptr w ∧
      Events r l lptr left lo x fst m i k ∧ Events r h rptr hi right y snd n j t ∧
      out=fst++.reverse (some lo) (some hi)::snd ∧
      work=m+n+f.answer.2+(trimSlice .high e.point.1 a.left).2+(trimSlice .low g.point.1 a.right).2 ∧
      send=i+j+40 ∧ setup=u+w+k+t

variable {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {rs : List (ScanReply EdgeLabels EdgeLabels)} {out : List SourcePacket} {ptr : Root S}
  {bands : List (StoredBand S T G)} {work send : ℕ}

theorem perform (held : Held route p q s ptr) (plan : log.Output bands work)
    (sent : emit route log left right rs out send) :
    ∃setup,Events route log ptr left right rs out work send setup ∧ setup≤overhead log := by
  induction log generalizing ptr bands work send left right rs out with
  | stop p q s =>
    obtain ⟨rfl,rfl,rfl⟩ := sent
    refine ⟨0,⟨rfl,rfl,rfl,?_⟩,le_rfl⟩
    rcases plan with ⟨eq,_,rfl⟩|⟨f,a,ord,_,_,rfl⟩
    · exact .inl ⟨eq,rfl,ite_eq_left eq⟩
    · obtain ⟨next,run,saved⟩ := held.suspend a
      exact .inr ⟨f,a,next,run,saved,ite_eq_right ord.1.ne⟩
  | @selected _ p q _ _ _ a c _ _ _ _ _ l r =>
    obtain ⟨_,_,m,n,front,back,_,rfl⟩ := plan
    obtain ⟨v,x,y,chosen,fst,snd,i,j,eq,found,first,last,rfl,rfl⟩ := sent
    obtain ⟨lptr,u,one,ls,fee⟩ := mount route p (.selected c) a.left
    obtain ⟨rptr,w,two,rs,fee'⟩ := mount route (.selected c) q a.right
    obtain ⟨k,go,paid⟩ := l ls front first
    obtain ⟨t,rest,paid'⟩ := r rs back last
    exact ⟨_,⟨v,x,y,chosen,fst,snd,m,n,i,j,lptr,rptr,u,w,k,t,eq,held.selection a found,
      (children route a).1,(children route a).2,one,two,go,rest,rfl,rfl,rfl,rfl⟩,by rw [overhead];omega⟩
  | @inverted _ p q _ _ _ a e g _ _ _ l r =>
    obtain ⟨_,_,m,n,front,back,_,rfl⟩ := plan
    obtain ⟨v,x,y,lo,hi,fst,snd,i,j,eq,le,re,first,last,rfl,rfl⟩ := sent
    obtain ⟨lptr,u,one,ls,fee⟩ := mount route p (.equality e) (trimSlice .high e.point.1 a.left).1
    obtain ⟨rptr,w,two,rs,fee'⟩ := mount route (.equality g) q (trimSlice .low g.point.1 a.right).1
    rw [price,ite_eq_left (show boundary p (.equality e) from .inr rfl)] at fee
    rw [price,ite_eq_left (show boundary (.equality g) q from .inl rfl)] at fee'
    have read := held.hit a
    obtain ⟨k,go,paid⟩ := l ls front first
    obtain ⟨t,rest,paid'⟩ := r rs back last
    exact ⟨_,⟨v,x,y,lo,hi,fst,snd,m,n,i,j,lptr,rptr,u,w,k,t,_,eq,read,le,re,
      by rw [←(children route a).1];exact trim ..,
      by rw [←(children route a).2];exact trim ..,
      one,two,go,rest,rfl,rfl,rfl,rfl⟩,by rw [overhead];omega⟩

end Guards

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
