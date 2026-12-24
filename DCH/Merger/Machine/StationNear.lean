module

public import DCH.Merger.Machine.ScanWindow
public import DCH.Merger.Machine.StationLoad
import Mathlib.Tactic

/-! Guard acquisition for the two local passes. The lower bound is the
lesser of the left guard and its source anchor. The right bound is the
greater of the right guard and its anchor. No exterior link is read. -/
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

local notation "Old" => SiteEnd S V G
variable {p q : SiteEnd S V G} {seeds : List StationSeed} {start : StationSeed}

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}


def nearRoute (direction : Bool) (slots : Array ℕ) (x y : StationNode) (l r : Point) : Router :=
  ⟨direction,slots,min x.seed.origin.1 l.1,max y.seed.origin.1 r.1,x.port,y.port⟩

/-- The charge covers two name tests, two station reads, the two
coordinate comparisons, loading the local ports and allocating the
input record. Each seed allocation is charged by walkTo. -/
def nearStations (book : StationStore) (direction : Bool) (slots : Array ℕ)
    (a b : Word) (l r : Point) : TimeM ℕ (Option StationInput) := do
  TimeM.tick 28
  let .ptr low := a | return none
  let .ptr high := b | return none
  let some x := book low | return none
  let some y := book high | return none
  let out ← walkTo book high 26 low
  pure (out.map fun seeds => ⟨nearRoute direction slots x y l r,x.seed,seeds⟩)

def Router.around (dir : Bool) (slots : Array ℕ) (port : Old → EndPort)
    (c e : Old) (l r : Point) : Router :=
  ⟨dir,slots,min c.point.1 l.1,max e.point.1 r.1,port c,port e⟩

theorem near_route (d : Bool) (slots : Array ℕ) (port : Old → EndPort)
    (w : Expanded part) {l r : Point} (reached : w.Reached l r)
    (gap : w.low.point.1<l.1 ∧ r.1<w.high.point.1)
    (first_ : ∀z : EqEnd, z.point.1≠l.1) (last_ : ∀z : EqEnd, z.point.1≠r.1) :
    Router.Narrows S T G ⟨d,slots,w.low.point.1,w.high.point.1,port w.low,port w.high⟩
      (Router.around d slots port c e l r) c.point.1 e.point.1 := by
  have ll := (w.left.sites table).order
  have hh := (w.right.sites table).order
  refine ⟨rfl,rfl,le_min ll gap.1.le,max_le hh gap.2.le,
    ⟨min_le_left ..,le_max_left ..⟩,?_,?_,?_,?_⟩
  · change min c.point.1 l.1<c.point.1 ↔ w.low.point.1<c.point.1
    rcases reached.1 with eq|lt
    · rw [eq] at gap ⊢
      simp [min_eq_left gap.1.le]
    · exact iff_of_true ((min_le_right _ _).trans_lt lt) (gap.1.trans lt)
  · change e.point.1<max e.point.1 r.1 ↔ e.point.1<w.high.point.1
    rcases reached.2 with eq|lt
    · rw [eq] at gap ⊢
      simp [max_eq_left gap.2.le]
    · exact iff_of_true (lt.trans_le (le_max_right _ _)) (lt.trans gap.2)
  · intro z same
    change z.point.1=min c.point.1 l.1 at same
    rcases reached.1 with eq|lt
    · rw [eq] at gap
      simp [Router.around,eq,min_eq_left gap.1.le]
    · exact (first_ z (same.trans (min_eq_right lt.le))).elim
  · intro z same
    change z.point.1=max e.point.1 r.1 at same
    rcases reached.2 with eq|lt
    · rw [eq] at gap
      simp [Router.around,eq,max_eq_left gap.2.le]
    · exact (last_ z (same.trans (max_eq_right lt.le))).elim

theorem load_near {book : StationStore} {nameAt : Old → ℕ} {port : Old → EndPort}
    (line : StationLine book nameAt port whole) (d : Bool) (slots : Array ℕ)
    (part : whole.Local c e) (l r : Point) (short : part.live.records.length≤26) :
    let found := nearStations book d slots (.ptr (nameAt c)) (.ptr (nameAt e)) l r
    (∃x,found.ret=some x ∧ x.head.Valid c ∧ List.Forall₂ StationSeed.Valid x.seeds part.live.records ∧
      x.route=Router.around d slots port c e l r) ∧
    found.time=16*part.live.records.length+36 := by
  have live := (line.slice part).2.1
  obtain ⟨x,hx⟩ := live.first
  obtain ⟨y,hy⟩ := live.last
  obtain ⟨⟨seeds,report,valid⟩,paid⟩ := walk_exact live 26 short
  simp only [nearStations,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,hx.read_,hy.read_,report,
    TimeM.ret_pure,TimeM.time_pure,Option.map_some,paid,nearRoute,hx.seed.1,hy.seed.1,hx.port_,hy.port_]
  exact ⟨⟨_,rfl,hx.seed,valid,rfl⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
