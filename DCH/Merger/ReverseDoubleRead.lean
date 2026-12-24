module

public import DCH.Merger.ReverseOpenRead
public import DCH.Merger.ReestablishConsumeJoin
import Mathlib.Tactic

/-! The double-cut branch has no closed interval. Link the old two
openings to the fresh block, run the joined splitter, and splice the
result between both adjusted neighbors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter Reestablish
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "N" => PointCertificate T S K
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "R" => discretize S K
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {source : CandidateTable V} {v : SpliceView} {d : Bool} {x lo hi : ℝ}
  {p q : SiteEnd T S K} {s : HeldSites tab p q} {work : ℕ} {es : List (PhaseEvent T S K)}

local notation "Y₀" => EdgeEquality V S K
local notation "X₀" => EdgeEquality S V G
variable {i j : PointCertificate V S K} {u z : PointCertificate T S K}
  {a b : EdgeEquality V S K}

def JoinRead (v : SpliceView) (left : Archived source (.selected i) (.equality a))
    (right : Archived source (.equality b) (.selected j)) (finger : Cursor D x)
    (s : HeldSites tab (.selected u) (.selected z)) (time : ℕ) : Prop :=
  let full := tab.joinSlice left.saved.rows.first (left.saved.rows.size+v.fresh.length+right.saved.rows.size)
  let joined := SplitterJoin.join (OpenBoundary.window left).block.ends
    (OpenBoundary.window right).block.ends (v.fresh.map Prod.fst)
  ∃(array : AlignedArray D u.origin.1 z.origin.1) (d : SiteInput T) (setup work steps : ℕ),
    ReadSite finger (.selected u) (.selected z) array setup ∧
    JoinExecution joined u z (chainRecord T d) tab full array s work steps ∧
    time=OpenBoundary.windowReads left+OpenBoundary.windowReads right+5*v.fresh.length+setup+steps+24

theorem JoinedFrom.read (left : Archived source (.selected i) (.equality a))
    (right : Archived source (.equality b) (.selected j)) (finger : Cursor D x)
    (pos : x∈Icc u.origin.1 z.origin.1) (core : JoinedLog tab u z) (src : JoinedFrom left right v core)
    (width : u.origin.1<z.origin.1) (model : RoofSite T S R K u.origin.1 z.origin.1) :
    ∃time, JoinRead v left right finger core.ready time ∧
      time≤OpenBoundary.windowReads left+OpenBoundary.windowReads right+5*v.fresh.length+
        34*(core.work+(core.events.map (PhaseEvent.work W)).sum)+20*closedColumns D u.origin.1 z.origin.1+149 := by
  obtain ⟨d,trace⟩ := src
  obtain ⟨array,setup,scanned,cost⟩ := read_site (p:=.selected u) (q:=.selected z) finger pos core.ready width model
  obtain ⟨t,run,bill⟩ := trace.execute core.ordered array
  have small := measured_events W core.events core.ordered.realized
  dsimp only [SiteEnd.point] at cost
  exact ⟨_,⟨array,d,setup,core.work,t,scanned,run,rfl⟩,by omega⟩

inductive DoubleRead (v : SpliceView) (read : GuardAccess) {source : CandidateTable V} {tab : CandidateTable T} :
    HeldSegment S K source → HeldSegment S K source → List (HeldSegment S K tab) → ℕ → Prop
  | join {a b c f : Y₀} {i j : C} {u z : N} {start stop : Y}
      (before : HeldSites source (.equality a) (.equality b))
      (after : HeldSites source (.equality c) (.equality f))
      (head : HeldSites source (.equality a) (.selected i)) (tail : HeldSites source (.selected j) (.equality f))
      (lo : Archived source (.selected i) (.equality b)) (hi : Archived source (.equality c) (.selected j))
      (one : before.LastOpen head lo) (two : after.FirstOpen tail hi)
      (first : u.origin=i.origin) (last : z.origin=j.origin)
      (keepL : start.point=a.point) (keepR : stop.point=f.point)
      {walkL walkR atLeft atRight inside} {left : Cursor D i.origin.1} {right : Cursor D j.origin.1}
      (lower : ShieldWalk (S:=S) (K:=K) read b.point i.origin.1 false left walkL)
      (upper : ShieldWalk (S:=S) (K:=K) read c.point j.origin.1 true right walkR)
      (front : HeldSites tab (.equality start) (.selected u))
      (core : HeldSites tab (.selected u) (.selected z))
      (back : HeldSites tab (.selected z) (.equality stop))
      (side₁ : WingRead v left false head front atLeft)
      (side₂ : WingRead v right true tail back atRight)
      (inner : JoinRead v lo hi left core inside) :
      DoubleRead v read ⟨a,b,before⟩ ⟨c,f,after⟩ [⟨start,stop,front.append (core.append back)⟩]
        (walkL+walkR+atLeft+atRight+inside+26)

def ReadDouble (v : SpliceView) (G : Finset Shortcut) (left right : HeldSegment S K source)
    (out : List (HeldSegment S K tab)) (work : ℕ) : Prop :=
  ∀read : GuardAccess, read.Valid S V G K →
    ∃time,DoubleRead v read left right out time ∧
      time≤34*work+20*openColumns D left.b.point.1 right.a.point.1+5*v.fresh.length+2200

theorem read_double {g h k m : X₀} {start stop : Y} {Q : Finset C}
    (l : OwnedMargin (K:=K) source g h) (r : OwnedMargin (K:=K) source k m)
    (head : HeldSites source (.equality l.lo) (.selected i)) (tail : HeldSites source (.selected j) (.equality r.hi))
    (lo : Archived source (.selected i) (.equality l.hi)) (hi : Archived source (.equality r.lo) (.selected j))
    (one : l.cells.LastOpen head lo) (two : r.cells.FirstOpen tail hi)
    (first : u.origin=i.origin) (last : z.origin=j.origin)
    (keepL : start.point=l.lo.point) (keepR : stop.point=r.hi.point)
    (bound₁ : closedColumns D i.origin.1 l.hi.point.1≤16) (bound₂ : closedColumns D r.lo.point.1 j.origin.1≤16)
    (left : WingResult v false head (.equality start) (.selected u) tab Q)
    (right : WingResult v true tail (.selected z) (.equality stop) tab Q)
    (core : JoinedLog tab u z) (src : JoinedFrom lo hi v core)
    (gap : l.hi.point.1<r.lo.point.1) (model : RoofSite T S R K u.origin.1 z.origin.1) :
    ReadDouble v G l.block r.block [⟨start,stop,left.ready.append (core.ready.append right.ready)⟩]
      (left.work+right.work+(OpenBoundary.windowReads lo+OpenBoundary.windowReads hi)+core.work+
       ((left.events++core.events++right.events).map (PhaseEvent.work W)).sum) := by
  intro read valid
  have before : i.origin.1<l.hi.point.1 := lo.valid.2.1.1
  have after : r.lo.point.1<j.origin.1 := hi.valid.2.1.1
  have ll := valid.left (guard:=h) (x:=i.origin.1) (l.stop ▸ before.le) (l.stop ▸ bound₁)
  have rr := valid.right (guard:=k) (x:=j.origin.1) (r.start ▸ after.le) (r.start ▸ bound₂)
  rw [←l.stop] at ll
  rw [←r.start] at rr
  obtain ⟨cur,ls,walkL,oneCost⟩ := ll
  obtain ⟨far,rs,walkR,twoCost⟩ := rr
  obtain ⟨p,side₁,pre⟩ := left.action.execute cur (congrArg Prod.fst first.symm)
  obtain ⟨q,side₂,post⟩ := right.action.execute far (congrArg Prod.fst last.symm)
  have width : u.origin.1<z.origin.1 := by rw [first,last];exact before.trans (gap.trans after)
  have pos : i.origin.1∈Icc u.origin.1 z.origin.1 := by rw [←first];exact ⟨le_rfl,width.le⟩
  obtain ⟨n,inner,bill⟩ := JoinedFrom.read lo hi cur pos core src width model
  have scan₁ := scan_two (S:=S) (K:=K) (m:=l.hi.point.1)
    (congrArg Prod.fst first.symm).le (congrArg Prod.fst last).le
  have scan₂ := scan_two (S:=S) (K:=K) (m:=r.lo.point.1) (le_refl l.hi.point.1) (le_refl j.origin.1)
  have oldL := open_le_closed D i.origin.1 l.hi.point.1
  have oldR := open_le_closed D r.lo.point.1 j.origin.1
  have other := open_le_closed D l.hi.point.1 j.origin.1
  refine ⟨_,.join l.cells r.cells head tail lo hi one two first last keepL keepR
    walkL walkR left.ready core.ready right.ready side₁ side₂ inner,?_⟩
  simp only [OwnedMargin.block,List.map_append,List.sum_append]
  omega

end DCH.Merger.Historical
