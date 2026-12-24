module

public import DCH.Merger.Machine.ScanSavedLedger
public import DCH.Merger.Machine.ScanStreamCall
import Mathlib.Tactic

/-! Expose the continuation stream from the actual Phase I query results.
The slots are links to the stored bands. The later row publication pays
for reading these links and appending the cells to the shared spine. -/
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

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value

inductive OpenCallTape (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S) :
    (a b : Point) → Slice Input → AlignedArray D a.1 b.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | empty {a b : Point} {o : AlignedArray D a.1 b.1} (same : a.1=b.1) :
    OpenCallTape route sta mov base valid table a b sl o l r [] [] 2 []
  | tree {p q : End} (log : RecordedEvents W p q (.fresh sl) events)
      (rows : SliceRows p.point q.point sl) (frame : CandidateFrame table p.point q.point sl)
      (o : AlignedArray D p.point.1 q.point.1)
      (run : treeRun route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r bands packets ticks) :
    OpenCallTape route sta mov base valid table p.point q.point sl o (some l) (some r)
      ((bands.map StoredBand.band).map .ordinary) packets (ticks+4) (bands.flatMap StoredBand.slots)
  | miss {a b : Point} (o : AlignedArray D a.1 b.1) (back : Bool)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (start : (if back then r else l)=none)
      (no : (boundaryScan sta mov (frame.aligned rows o.width base valid) o back).ret.1=none) :
    OpenCallTape route sta mov base valid table a b sl o l r [.reversed (.cut a.1) (.cut b.1)]
      [.reverse none none] ((boundaryScan sta mov (frame.aligned rows o.width base valid) o back).time+24) []
  | prefixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o false).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (next : OpenCallTape route sta mov base valid table e.point b (trimSlice .low e.point.1 sl).1
        (o.split sorted _ pos).right (some ref_) r bs ps n kept) :
    OpenCallTape route sta mov base valid table a b sl o none r (.reversed (.cut a.1) (.equality e)::bs)
      (.reverse none (some ref_)::ps)
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o false).time+24+
        (o.split sorted _ pos).work+(trimSlice .low e.point.1 sl).2+n) kept
  | suffixHit {a b : Point} (o : AlignedArray D a.1 b.1)
      (rows : SliceRows a b sl) (frame : CandidateFrame table a b sl)
      (e : EqEnd) (pos : e.point.1∈Set.Icc a.1 b.1)
      (answer : let reply := (boundaryScan sta mov (frame.aligned rows o.width base valid) o true).ret
                reply.1=some e.point ∧ route.cross reply.1 reply.2=some ref_)
      (next : OpenCallTape route sta mov base valid table a e.point (trimSlice .high e.point.1 sl).1
        (o.split sorted _ pos).left l (some ref_) bs ps n kept) :
    OpenCallTape route sta mov base valid table a b sl o l none (bs++[.reversed (.equality e) (.cut b.1)])
      (ps++[.reverse (some ref_) none])
      ((boundaryScan sta mov (frame.aligned rows o.width base valid) o true).time+24+
        (o.split sorted _ pos).work+(trimSlice .high e.point.1 sl).2+n) kept

variable {K : Finset Shortcut}

inductive ResumeCallTape (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S)
    {p q : PointCertificate S V K} (s : PayloadState S) :
    (a : Former p T (discretize T G) G) → (b : Former q T (discretize T G) G) →
    AlignedArray D a.endpoint.point.1 b.endpoint.point.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | held (c d : PointCertificate S T G) (left : p.origin=c.origin) (right : q.origin=d.origin)
      (log : RecordedEvents W (.selected c) (.selected d) s events)
      (rows : SliceRows c.origin d.origin s.rows) (frame : CandidateFrame table c.origin d.origin s.rows)
      (o : AlignedArray D c.origin.1 d.origin.1)
      (run : treeRun route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r resultList ps ticks) :
    ResumeCallTape route sta mov base valid table s (.retains c left) (.retains d right) o (some l) (some r)
      ((resultList.map StoredBand.band).map .ordinary) ps (ticks+4) (resultList.flatMap StoredBand.slots)
  | split {a : Former p T U G} {b : Former q T U G} (inv : a.red=none ∨ b.blue=none) (op : StoredOpening a b s) (u : IE)
      (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
      (same : u.point=(s.rows.get op.i op.bound).p)
      (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
      (pick : route.pivot (s.rows.first+op.i) (s.rows.get op.i op.bound).p
        (o.split sorted _ pos).vertical.2=some pivot)
      (left : OpenCallTape route sta mov base valid table a.endpoint.point u.point (s.rows.left (op.i+1) op.bound)
        (o.split sorted _ pos).left l pivot resultList xs m first)
      (right : OpenCallTape route sta mov base valid table u.point b.endpoint.point (s.rows.right (op.i+1) op.bound)
        (o.split sorted _ pos).right pivot r H ys n last) :
    ResumeCallTape route sta mov base valid table s a b o l r (resultList++H) (xs++ys)
      (op.work+(o.split sorted _ pos).work+m+n+18) (first++last)

local notation "Old" => SiteEnd S V G

inductive ForwardCallTape (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (tab : CandidateTable S)
    (arr : ColumnArray D) :
    {p q : Old} → StoredCell p q → Updated T U G p → Updated T U G q →
    Option PhaseRef → Option PhaseRef → List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | opened (p q : Old) (s : Slice Input) (rows edge ord) (a : Updated T U G p) (b : Updated T U G q)
      (span : a.current.point.1≤b.current.point.1)
      (range : GuardedArray arr a.current.point.1 b.current.point.1)
      (run : OpenCallTape route sta mov base valid tab a.current.point b.current.point s
        (.init arr sorted _ _ span range) l r bs ps time kept) :
    ForwardCallTape route sta mov base valid tab arr (.opened p q s rows edge ord) a b l r bs ps
      (alignmentWork arr a.current.point.1 b.current.point.1+time) kept
  | suspended (p q : PointCertificate S V G) (s : PayloadState S) (rows gap colors)
      (a : Former p T U G) (b : Former q T U G)
      (span : a.endpoint.point.1≤b.endpoint.point.1)
      (range : GuardedArray arr a.endpoint.point.1 b.endpoint.point.1)
      (run : ResumeCallTape route sta mov base valid tab s a b (.init arr sorted _ _ span range)
        l r bs ps time kept) :
    ForwardCallTape route sta mov base valid tab arr (.suspended p q s rows gap colors) (.selected p a) (.selected q b)
      l r bs ps (alignmentWork arr a.endpoint.point.1 b.endpoint.point.1+time) kept

def stepReadTape {p q : Old} (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (arr : ColumnArray D) (c : Historical.Cell table p q) (l r : Option PhaseRef)
    (bs : List (SiteBand S T G)) (ps : List SourcePacket) (time : ℕ) (kept : List SearchSlot) : Prop :=
  match p,q,c with
  | _,_,.forward _ _ rec_ .. =>
    ∃a b,ForwardCallTape route sta mov base valid table arr rec_.cell a b l r bs ps time kept
  | _,_,.reverse .. => ps=[.reverse l r] ∧ time=8 ∧ kept=[]

inductive PassReadTape (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape D EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (table : CandidateTable S) : {p q : Old} → Sites table p q → ColumnArray D →
      Option PhaseRef → List StationSeed → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → List SearchSlot → Prop
  | done (p : Old) (arr : ColumnArray D) (left : Option PhaseRef) :
      PassReadTape route sta mov base valid table (.done p) arr left [] left [] [] 1 []
  | step {p q r : Old} {c : Historical.Cell table p q} {s : Sites table q r}
      {mid : Option PhaseRef} (arr : ColumnArray D) (seed : StationSeed) (origin : seed.origin=q.point)
      (pick : route.reuse sta mov arr seed=some mid)
      (head : stepReadTape route sta mov base valid (arr.align q.point.1).1 c left mid headBands front m first)
      (tail : PassReadTape route sta mov base valid table s (arr.align q.point.1).2.1 mid inputs last
        tailBands back n lastSlots) :
      PassReadTape route sta mov base valid table (.step c s) arr left (seed::inputs) last
        (headBands++tailBands) (front++back) ((arr.align q.point.1).2.2.2+m+n+37) (first++lastSlots)

variable {a b : Point} {sl : Slice (SiteInput S)}
  {o : AlignedArray (UpperChain (discretize T G)) a.1 b.1} {l r : Option PhaseRef}
  {bs : List (SiteBand S T G)} {ps : List SourcePacket} {t : ℕ} {kept : List SearchSlot}
  {arr : ColumnArray (UpperChain (discretize T G))}

theorem OpenCallTape.erase
    (run : OpenCallTape route sta mov base validBase table a b sl o l r bs ps t kept) :
    OpenCall route sta mov base validBase table a b sl o l r bs ps t := by
  induction run with
  | empty same => exact .empty same
  | tree log rows frame o step => exact .tree log rows frame o step
  | miss o back rows frame start no => exact .miss o back rows frame start no
  | prefixHit o rows frame e pos answer _ ih => exact .prefixHit o rows frame e pos answer ih
  | suffixHit o rows frame e pos answer _ ih => exact .suffixHit o rows frame e pos answer ih

theorem ResumeCallTape.erase {p q : PointCertificate S V K} {s : PayloadState S}
    {u : Former p T (discretize T G) G} {v : Former q T (discretize T G) G}
    {outer : AlignedArray (UpperChain (discretize T G)) u.endpoint.point.1 v.endpoint.point.1}
    (run : ResumeCallTape route sta mov base validBase table s u v outer l r bs ps t kept) :
    ResumeCall route sta mov base validBase table s u v outer l r bs ps t := by
  cases run with
  | held c d ep eq log rows frame o step => exact .held c d ep eq log rows frame _ step
  | split inv op u o same pos pick left right => exact .split inv op u _ same pos pick left.erase right.erase

theorem ForwardCallTape.erase {p q : SiteEnd S V G} {s : StoredCell p q}
    {u : Updated T (discretize T G) G p} {v : Updated T (discretize T G) G q}
    (run : ForwardCallTape route sta mov base validBase table arr s u v l r bs ps t kept) :
    ForwardCall route sta mov base validBase table arr s u v l r bs ps t := by
  cases run with
  | opened p q s rows edge ord a b span range exec => exact .opened p q s rows edge ord _ _ span range exec.erase
  | suspended p q s rows gap colors a b span range exec =>
    exact .suspended p q s rows gap colors _ _ span range exec.erase

theorem stepReadTape.erase {p q : SiteEnd S V G} {c : Historical.Cell table p q}
    (run : stepReadTape route sta mov base validBase arr c l r bs ps t kept) :
    stepRead route sta mov base validBase arr c l r bs ps t := by
  cases c with
  | forward =>
    obtain ⟨u,v,exec⟩ := run
    exact ⟨u,v,exec.erase⟩
  | reverse => exact ⟨run.1,run.2.1⟩

theorem PassReadTape.erase {p q : SiteEnd S V G} {s : Sites table p q} {seeds : List StationSeed}
    (run : PassReadTape route sta mov base validBase table s arr l seeds r bs ps t kept) :
    PassRead route sta mov base validBase table s arr l seeds r bs ps t := by
  induction run with
  | done p arr left => exact .done p arr left
  | step arr seed origin pick head _ ih => exact .step arr seed origin pick head.erase ih


end DCH.Merger.Physical.PaperReplace.EqualityIndex
