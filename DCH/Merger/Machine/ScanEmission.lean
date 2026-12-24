module

public import DCH.Merger.Machine.ScanRouter

/-! Emit address-bearing packets at the same splitter nodes that
issued the searches. The recursive responses occupy the left subtree,
the current node and the right subtree, in that order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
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

variable {route : Router} {p q : SiteEnd S T G} {s : PayloadState S} {es : List (PhaseEvent S T G)}
  {bs : List (StoredBand S T G)} {work : ℕ} {log : RecordedEvents (sharpWindows S (discretize T G)) p q s es}
  {rs : List (ScanReply EdgeLabels EdgeLabels)}
local notation "fits_" => Router.Fits route sta mov value
local notation "emit_" => fun b => packetBand value (SiteBand.ordinary (StoredBand.band b))

abbrev resultsFor (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels) :=
  List.Forall₂ (ScanReply.Correct (T:=T) (H:=G) sta mov)

theorem split_results {F Gs : List Event} {e : Event}
    (checked : resultsFor sta mov rs (F++e::Gs)) :
    ∃l v r,rs=l++v::r ∧ resultsFor sta mov l F ∧ ScanReply.Correct sta mov v e ∧
      resultsFor sta mov r Gs := by
  obtain ⟨x,front⟩ := (show ∃x,resultsFor sta mov x F ∧ x=rs.take F.length from
    ⟨_,List.forall₂_take_append _ F _ checked,rfl⟩)
  have tail := List.forall₂_drop_append _ F _ checked
  generalize hx : rs.drop F.length=ys at tail
  cases tail with
  | cons head rest =>
    refine ⟨x,_,_,?_,front.1,head,rest⟩
    rw [front.2,←hx,List.take_append_drop]

/-- The event and result lists describe the traversal. At runtime the
two child calls receive their own answers. Output is joined by two
saved tail links. A leaf costs eight units (case test, possible packet
allocation and field writes). An internal node allows forty for the
saved frame, endpoint tests, two reads of incident labels, one optional
reverse packet and linking. Splitter queries and scans are separate. -/
def deliver (router : Router) {p q : End} {s events} (tree : RecordedEvents W p q s events)
    (left right : PhaseRef) (answers : List Reply) (out : List SourcePacket) (time : ℕ) : Prop :=
  match tree with
  | .stop p q _ => answers=[] ∧ out=(if p.point.1=q.point.1 then [] else [.forward left right]) ∧ time=8
  | @RecordedEvents.selected _ _ _ _ _ st _ _ _ _ _ a _ _ _ _ l r =>
    ∃v x y chosen fst snd m n,answers=x++v::y ∧ router.choose (st.rows.first+a.rank)=some chosen ∧
      deliver router l left chosen x fst m ∧ deliver router r chosen right y snd n ∧
      out=fst++snd ∧ time=m+n+40
  | @RecordedEvents.inverted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    ∃(v : Reply),∃x y lo hi fst snd m n,answers=x++v::y ∧
      router.cross v.answer.left v.left=some lo ∧ router.cross v.answer.right v.right=some hi ∧
      deliver router l left lo x fst m ∧ deliver router r hi right y snd n ∧
      out=fst++.reverse (some lo) (some hi)::snd ∧ time=m+n+40

theorem deliver_exact (fit : fits_) (output : log.Output bs work)
    (data : CandidateFrame table p.point q.point s.rows) (low : route.lo≤p.point.1)
    (high : q.point.1≤route.hi) (valid : resultsFor sta mov rs es) :
    deliver route log (value p) (value q) rs (bs.map emit_) (48*es.length+8) := by
  induction log generalizing bs work rs with
  | stop p q s =>
    cases valid
    rcases output with ⟨same,rfl,_⟩|⟨f,a,ord,_,rfl,_⟩
    · exact ⟨rfl,by simp [same],rfl⟩
    · exact ⟨rfl,by simp [ord.1.ne];rfl,rfl⟩
  | @selected s p q F Gs f a c same l r left right il ir =>
    obtain ⟨fs,gs,m,n,lout,rout,rfl,_⟩ := output
    obtain ⟨x,u,y,eq,front,_,back⟩ := split_results valid
    obtain ⟨lf,rf⟩ := data.ssplit a.rank a.bound
    have lframe : CandidateFrame table p.point c.origin a.left := same ▸ lf
    have rframe : CandidateFrame table c.origin q.point a.right := same ▸ rf
    have h := fit.atIndex (i:=a.rank) (h:=a.bound) data.backing same
    have first := il lout lframe low (r.1.le.trans high) front
    have last := ir rout rframe (low.trans l.1.le) high back
    exact ⟨_,_,_,_,_,_,_,_,eq,h,first,last,List.map_append,by simp;omega⟩
  | @inverted s p q F Gs f a e g hit left right il ir =>
    obtain ⟨fs,gs,m,n,lout,rout,rfl,_⟩ := output
    obtain ⟨x,u,y,eq,front,checked,back⟩ := split_results valid
    obtain ⟨lf,rf⟩ := data.ssplit a.rank a.bound
    have lframe := lf.trimHigh e.point hit.left.2.le
    have rframe := rf.trimLow g.point hit.right.1.le
    have middle := (hit.left.2.trans hit.right.1).le
    obtain ⟨answer₁,answer₂⟩ := fit.hits low high hit checked
    have first := il lout lframe low (middle.trans (hit.right.2.trans high)) front
    have last := ir rout rframe ((low.trans hit.left.1).trans middle) high back
    exact ⟨_,_,_,_,_,_,_,_,_,eq,answer₁,answer₂,first,last,List.map_append,by simp;omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
