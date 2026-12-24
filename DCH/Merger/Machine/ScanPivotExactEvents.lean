module

public import DCH.Merger.Machine.ScanPivotExactCut
import Mathlib.Tactic

/-! Execute the exact splitter decisions on a single static, level-linked backing tree. Suspensions explicitly retain the continuation for each produced band. Every trim and every pivot recovery is charged in this execution. -/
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



namespace Shared
open OracleArray.ProbeTree.Interval
local notation "IAnswer" => OracleArray.ProbeTree.Interval.Answer
local notation "ask" => OracleArray.ProbeTree.Interval.query
variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}
  {load : ι → Candidate S} {f : PayloadQuery s p q}


namespace Exact
open OracleArray.ProbeTree.Replay

def Events (r : Router) (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S) {p q : End} {s events}
    (tree : RecordedEvents W p q s events) (task : Task L s)
    (left right : PhaseRef) (replies : List Reply) (out : List SourcePacket)
    (bands : List (StoredBand S T G)) (work send after : ℕ) : Prop :=
  match tree with
  | .stop p q s =>
    replies=[] ∧ send=8 ∧
      ((p.point.1=q.point.1 ∧ work=0 ∧ out=[] ∧ after=0 ∧ bands=[]) ∨
      ∃(f : PayloadQuery s p q) (a : PayloadPause f),∃next,
        Stopped ports load a task next work ∧ after=credit next ∧ out=[.forward left right] ∧
        bands=[.normal p q a.saved] ∧ Nonempty (History a.saved) ∧ Indexed r L load a.saved.rows)
  | @RecordedEvents.selected _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ l h =>
    ∃F G v x y chosen fst snd m n i j lptr rptr u k hcost,
      replies=x++v::y ∧
      Cut ports load a task (some chosen) lptr rptr u ∧
      Events r ports load l lptr.start left chosen x fst F m i k ∧
      Events r ports load h rptr.start chosen right y snd G n j hcost ∧
      bands=F++G ∧ out=fst++snd ∧ work=m+n+u ∧ send=i+j+40 ∧ after=k+hcost
  | @RecordedEvents.inverted _ _ _ _ _ _ _ _ _ _ _ a e g _ l h =>
    ∃(v : Reply),∃F G x y lo hi fst snd m n i j lraw rraw,
      ∃lptr : Open L (trimSlice .high e.point.1 a.left).1,
      ∃rptr : Open L (trimSlice .low g.point.1 a.right).1,∃u k hcost tag,
      replies=x++v::y ∧
      Cut ports load a task tag lraw rraw u ∧
      r.cross v.answer.left v.left=some lo ∧ r.cross v.answer.right v.right=some hi ∧
      Clip t load .high e.point.1 lraw.tips lptr.tips (trimSlice .high e.point.1 a.left).2 ∧
      Clip t load .low g.point.1 rraw.tips rptr.tips (trimSlice .low g.point.1 a.right).2 ∧
      Events r ports load l lptr.start left lo x fst F m i k ∧
      Events r ports load h rptr.start hi right y snd G n j hcost ∧
      bands=F++.inverted e g::G ∧ out=fst++.reverse (some lo) (some hi)::snd ∧
      work=m+n+u+(trimSlice .high e.point.1 a.left).2+(trimSlice .low g.point.1 a.right).2 ∧
      send=i+j+40 ∧ after=k+hcost

variable {es : List (PhaseEvent S T G)}
  {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es} {left right : PhaseRef}
  {rs : List (ScanReply EdgeLabels EdgeLabels)} {out : List SourcePacket}
  {bands : List (StoredBand S T G)} {split send : ℕ}

theorem perform (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows) (task : Task L s)
    (hist : History s) (plan : log.Output bands split)
    (sent : emit route log left right rs out send) :
    ∃work after,Events route ports load log task left right rs out bands work send after ∧
      work+after≤credit task+7159*es.length+1 := by
  induction log generalizing bands split send left right rs out with
  | stop p q s =>
    obtain ⟨rfl,rfl,rfl⟩ := sent
    rcases plan with ⟨eq,rfl,rfl⟩|⟨f,a,ord,_,rfl,rfl⟩
    · exact ⟨0,0,⟨rfl,rfl,.inl ⟨eq,rfl,ite_eq_left eq,rfl,rfl⟩⟩,Nat.zero_le _⟩
    · obtain ⟨next,work,run,saved,paid⟩ := stop keys ports idx hist a task
      exact ⟨work,credit next,⟨rfl,rfl,.inr ⟨f,a,next,run,rfl,ite_eq_right ord.1.ne,rfl,saved,idx⟩⟩,
        by simp only [credit,PayloadPause.saved,List.length_nil] at paid ⊢;omega⟩
  | selected a _ _ _ _ _ _ l r =>
    obtain ⟨F,G,_,_,front,back,rfl,rfl⟩ := plan
    obtain ⟨v,x,y,chosen,fst,snd,i,j,eq,found,first,last,rfl,rfl⟩ := sent
    obtain ⟨lp,rp,u,go,price⟩ := cut keys ports idx a task hist
    have read : Cut ports load a task (some chosen) lp rp u := by
      simpa only [labels,Nat.add_sub_cancel,found.index a] using go
    obtain ⟨m,k,ld,lf⟩ := l (idx.sub (Nat.zero_le _) a.bound) lp.start (fresh _) front first
    obtain ⟨n,h,rd,rf⟩ := r (idx.sub (by have := a.bound;omega) le_rfl) rp.start (fresh _) back last
    exact ⟨_,_,⟨F,G,v,x,y,chosen,fst,snd,m,n,i,j,lp,rp,u,k,h,eq,read,ld,rd,rfl,rfl,rfl,rfl,rfl⟩,
      by rw [List.length_append,List.length_cons];omega⟩
  | inverted a e g _ _ _ l r =>
    obtain ⟨F,G,_,_,front,back,rfl,rfl⟩ := plan
    obtain ⟨v,x,y,lo,hi,fst,snd,i,j,eq,le,re,first,last,rfl,rfl⟩ := sent
    obtain ⟨lp,rp,u,go,price⟩ := cut keys ports idx a task hist
    obtain ⟨lptr,trimL,li,_⟩ := trim keys .high e.point.1 lp (idx.sub (Nat.zero_le _) a.bound)
    obtain ⟨rptr,trimR,ri,_⟩ := trim keys .low g.point.1 rp (idx.sub (by have := a.bound;omega) le_rfl)
    obtain ⟨m,k,ld,lf⟩ := l li lptr.start (fresh _) front first
    obtain ⟨n,h,rd,rf⟩ := r ri rptr.start (fresh _) back last
    have tl := trim_credit (dir:=.high) (cut:=e.point.1) a.left
    have tr := trim_credit (dir:=.low) (cut:=g.point.1) a.right
    simp only [startup] at lf rf price
    exact ⟨_,_,⟨v,F,G,x,y,lo,hi,fst,snd,m,n,i,j,lp,rp,lptr,rptr,u,k,h,_,eq,go,le,re,trimL,trimR,
      ld,rd,rfl,rfl,rfl,rfl,rfl⟩,by rw [List.length_append,List.length_cons];omega⟩


end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
