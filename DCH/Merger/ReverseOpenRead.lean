module

public import DCH.Merger.ReverseShieldWalk
public import DCH.Merger.ReestablishStitchedOpen
import Mathlib.Tactic

/-! A reverse streak with one old opening. Keep the exact linked
side and the old inclusive slice. The new crossing is supplied by the
boundary packet. Counting the incident fresh candidates is charged as
a full pass over the incoming list. -/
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

def ExtendRead (v : SpliceView) (d : Bool) (old : Slice (SiteInput V))
    (col : ℝ) (finger : Cursor D x) (s : HeldSites tab p q) (time : ℕ) : Prop :=
  let full := v.extensionSlice d tab old.first old.past col
  ∃(a : AlignedArray D p.point.1 q.point.1) (bands : List Inv) (setup steps : ℕ),
    ReadSite finger p q a setup ∧ RefineOrdinary R p q (.fresh full) a bands steps ∧
    KeptPayloads tab bands s ∧ time=v.fresh.length+setup+steps+14

theorem extend_read (v : SpliceView) (d : Bool) (old : Slice (SiteInput V)) (col : ℝ)
    (finger : Cursor D x) (pos : x∈Icc p.point.1 q.point.1)
    (log : OpenLog tab p q (v.extensionSlice d tab old.first old.past col))
    (width : p.point.1<q.point.1) (model : RoofSite T S R K p.point.1 q.point.1) :
    ∃time,ExtendRead v d old col finger log.ready time ∧
      time≤34*(v.fresh.length+log.work+(log.events.map (PhaseEvent.work W)).sum)+
        20*closedColumns D p.point.1 q.point.1+139 := by
  obtain ⟨a,setup,read,cost⟩ := read_site finger pos log.ready width model
  obtain ⟨t,run,bill⟩ := refine_ordinary log.produced.output (Reestablish.KeptPayloads.ordinary log.retained)
    log.ordered.realized a
  have small := measured_events W log.events log.ordered.realized
  exact ⟨_,⟨a,log.bands,setup,t,read,run,log.retained,rfl⟩,by omega⟩

local notation "Y₀" => EdgeEquality V S K

inductive OpenRead (v : SpliceView) (read : GuardAccess) {source : CandidateTable V} {tab : CandidateTable T} :
    Bool → HeldSegment S K source → Point → List (HeldSegment S K tab) → ℕ → Prop
  | left {a b : Y₀} {c f : Y} {shield : C} {u : N}
      (before : HeldSites source (.equality a) (.equality b))
      (head : HeldSites source (.equality a) (.selected shield))
      (old : Archived source (.selected shield) (.equality b))
      (piece : before.LastOpen head old) (same : u.origin=shield.origin) (kept : f.point=a.point)
      {walk atSide inside} {cur : Cursor D shield.origin.1}
      (loaded : ShieldWalk (S:=S) (K:=K) read b.point shield.origin.1 false cur walk)
      (side : HeldSites tab (.equality f) (.selected u)) (core : HeldSites tab (.selected u) (.equality c))
      (repair : WingRead v cur false head side atSide)
      (extend : ExtendRead v false old.saved.rows c.point.1 cur core inside) :
      OpenRead v read false ⟨a,b,before⟩ c.point [⟨f,c,side.append core⟩] (walk+atSide+inside+18)
  | right {a b : Y₀} {c f : Y} {shield : C} {u : N}
      (before : HeldSites source (.equality a) (.equality b))
      (tail : HeldSites source (.selected shield) (.equality b))
      (old : Archived source (.equality a) (.selected shield))
      (piece : before.FirstOpen tail old) (same : u.origin=shield.origin) (kept : f.point=b.point)
      {walk atSide inside} {cur : Cursor D shield.origin.1}
      (loaded : ShieldWalk (S:=S) (K:=K) read a.point shield.origin.1 true cur walk)
      (side : HeldSites tab (.selected u) (.equality f)) (core : HeldSites tab (.equality c) (.selected u))
      (repair : WingRead v cur true tail side atSide)
      (extend : ExtendRead v true old.saved.rows c.point.1 cur core inside) :
      OpenRead v read true ⟨a,b,before⟩ c.point [⟨c,f,core.append side⟩] (walk+atSide+inside+18)

def openWidth (L : List Point) (d : Bool) (guard hit : Point) :=
  if d then openColumns L hit.1 guard.1 else openColumns L guard.1 hit.1

def ReadOpening (v : SpliceView) (G : Finset Shortcut) (d : Bool) (prior : HeldSegment S K source)
    (hit : Point) (out : List (HeldSegment S K tab)) (work : ℕ) : Prop :=
  ∀read : GuardAccess, read.Valid S V G K →
    ∃time,OpenRead v read d prior hit out time ∧
      time≤34*work+20*openWidth D d (if d then prior.a.point else prior.b.point) hit+1200

theorem read_left_opening {i j : EdgeEquality S V G} {c f : Y} {shield : C} {u : N} {Q : Finset C}
    (m : OwnedMargin (K:=K) source i j)
    (prior : HeldSites source (.equality m.lo) (.selected shield))
    (old : Archived source (.selected shield) (.equality m.hi))
    (piece : m.cells.LastOpen prior old) (same : u.origin=shield.origin) (kept : f.point=m.lo.point)
    (bound : closedColumns D shield.origin.1 m.hi.point.1≤16)
    (rest : WingResult v false prior (.equality f) (.selected u) tab Q)
    (core : OpenLog tab (.selected u) (.equality c)
      (v.extensionSlice false tab old.saved.rows.first old.saved.rows.past c.point.1))
    (model : RoofSite T S R K u.origin.1 c.point.1) :
    ReadOpening v G false m.block c.point [⟨f,c,rest.ready.append core.ready⟩]
      (rest.work+(v.fresh.length+core.work)+
       ((rest.events++core.events).map (PhaseEvent.work W)).sum) := by
  intro read valid
  have pre : shield.origin.1≤m.hi.point.1 := old.valid.2.1.1.le
  have load := valid.left (guard:=j) (x:=shield.origin.1)
    (m.stop ▸ pre) (m.stop ▸ bound)
  rw [←m.stop] at load
  obtain ⟨cur,time,walk,short⟩ := load
  obtain ⟨n,fix,side⟩ := rest.action.execute cur (congrArg Prod.fst same.symm)
  have width : u.origin.1<c.point.1 :=
    lt_of_le_of_ne core.ready.order (fun eq => c.no_vertex u.rays.vertex eq)
  have pos : shield.origin.1∈Icc u.origin.1 c.point.1 := by rw [←same];exact ⟨le_rfl,width.le⟩
  obtain ⟨k,run,cost⟩ := extend_read (p:=.selected u) (q:=.equality c) v false old.saved.rows c.point.1 cur pos core width model
  have scan := scan_two (S:=S) (K:=K) (m:=m.hi.point.1) (congrArg Prod.fst same.symm).le (le_refl c.point.1)
  have oldCount := open_le_closed D shield.origin.1 m.hi.point.1
  refine ⟨_,.left m.cells prior old piece same kept walk rest.ready core.ready fix run,?_⟩
  dsimp only [openWidth,OwnedMargin.block,SiteEnd.point] at cost ⊢
  simp only [List.map_append,List.sum_append,Bool.false_eq_true,↓reduceIte]
  omega

theorem read_right_opening {i j : EdgeEquality S V G} {c f : Y} {shield : C} {u : N} {Q : Finset C}
    (m : OwnedMargin (K:=K) source i j)
    (prior : HeldSites source (.selected shield) (.equality m.hi))
    (old : Archived source (.equality m.lo) (.selected shield))
    (piece : m.cells.FirstOpen prior old) (same : u.origin=shield.origin) (kept : f.point=m.hi.point)
    (bound : closedColumns D m.lo.point.1 shield.origin.1≤16)
    (rest : WingResult v true prior (.selected u) (.equality f) tab Q)
    (core : OpenLog tab (.equality c) (.selected u)
      (v.extensionSlice true tab old.saved.rows.first old.saved.rows.past c.point.1))
    (model : RoofSite T S R K c.point.1 u.origin.1) :
    ReadOpening v G true m.block c.point [⟨c,f,core.ready.append rest.ready⟩]
      ((v.fresh.length+core.work)+rest.work+
       ((core.events++rest.events).map (PhaseEvent.work W)).sum) := by
  intro read valid
  have pre : m.lo.point.1≤shield.origin.1 := old.valid.2.1.1.le
  have load := valid.right (guard:=i) (x:=shield.origin.1)
    (m.start ▸ pre) (m.start ▸ bound)
  rw [←m.start] at load
  obtain ⟨cur,time,walk,short⟩ := load
  obtain ⟨n,fix,side⟩ := rest.action.execute cur (congrArg Prod.fst same.symm)
  have width : c.point.1<u.origin.1 :=
    lt_of_le_of_ne core.ready.order (fun eq => c.no_vertex u.rays.vertex eq.symm)
  have pos : shield.origin.1∈Icc c.point.1 u.origin.1 := by rw [←same];exact ⟨width.le,le_rfl⟩
  obtain ⟨k,run,cost⟩ := extend_read (p:=.equality c) (q:=.selected u) v true old.saved.rows c.point.1 cur pos core width model
  have scan := scan_two (S:=S) (K:=K) (m:=m.lo.point.1) (le_refl c.point.1) (congrArg Prod.fst same).le
  have oldCount := open_le_closed D m.lo.point.1 shield.origin.1
  refine ⟨_,.right m.cells prior old piece same kept walk rest.ready core.ready fix run,?_⟩
  dsimp only [openWidth,OwnedMargin.block,SiteEnd.point] at cost ⊢
  simp only [List.map_append,List.sum_append,↓reduceIte]
  omega

end DCH.Merger.Historical
