module

public import DCH.Merger.Machine.StationWalk

/-! Acquire the site range from the two saved guard pointers.
The inward tests inspect the old guard columns and take at most one
additional pointer on each side. All later scans reuse this result. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
variable {a b p q : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local p q}
  {nameAt : SiteEnd S V G → ℕ} {portAt_ : SiteEnd S V G → EndPort}

variable {book : StationStore} {z u : StationNode} {ss : Sites table p q}
local notation "line_" => StationLine book nameAt portAt_
local notation "stored_" => StationNode.Held book nameAt portAt_

structure StationInput where
  route : Router
  head : StationSeed
  seeds : List StationSeed

/-- The fixed cost covers two guard register tests, two node reads,
two comparisons, two extra pointers and their endpoint fields, and
building the result record. Up to 26 links belong to the core. -/
def loadStations (book : StationStore) (direction : Bool) (slots : Array ℕ)
    (a b : Word) (l r : Point) : TimeM ℕ (Option StationInput) := do
  TimeM.tick 52
  let .ptr low := a | return none
  let .ptr high := b | return none
  let some x := book low | return none
  let some y := book high | return none
  let some left := x.far book false l.1 | return none
  let some right := y.far book true r.1 | return none
  let out ← walkTo book high 26 low
  let route : Router := ⟨direction,slots,left.seed.origin.1,right.seed.origin.1,left.port,right.port⟩
  pure (out.map fun seeds => ⟨route,x.seed,seeds⟩)

theorem load_stations (line : line_ whole) (d : Bool) (slots : Array ℕ)
    (w : Expanded part) {l r : Point} (reached : w.Reached l r)
    (gap : w.low.point.1<l.1 ∧ r.1<w.high.point.1)
    (short : part.live.records.length≤26) :
    let call := loadStations book d slots (.ptr (nameAt p)) (.ptr (nameAt q)) l r
    (∃x,call.ret=some x ∧ x.head.Valid p ∧ List.Forall₂ StationSeed.Valid x.seeds part.live.records ∧
      x.route=⟨d,slots,w.low.point.1,w.high.point.1,portAt_ w.low,portAt_ w.high⟩) ∧
    call.time=16*part.live.records.length+60 := by
  obtain ⟨before,live,after_⟩ := line.slice part
  rw [w.prefix_eq] at before
  rw [w.suffix_eq] at after_
  have pre := before.split.2
  have post := after_.split.1
  obtain ⟨x,hx⟩ := live.first
  obtain ⟨y,hy⟩ := live.last
  obtain ⟨left,lo⟩ := pre.first
  obtain ⟨right,hi⟩ := post.last
  have foundL := pre.far_left hx lo gap.1 reached.1
  have foundR := post.far_right hy hi gap.2 reached.2
  obtain ⟨⟨seeds,report,valid⟩,paid⟩ := walk_exact live 26 short
  simp only [loadStations,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,hx.read_,hy.read_,foundL,
    foundR,report,TimeM.ret_pure,TimeM.time_pure,Option.map_some,paid,lo.seed.1,hi.seed.1,lo.port_,hi.port_]
  exact ⟨⟨_,rfl,hx.seed,valid,rfl⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
