module

public import DCH.Merger.Machine.ScanAttach
import Mathlib.Tactic

/-! Local acquisition and the two exterior ports have separate time
charges. The exterior read is confined to publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
namespace EqualityIndex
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


/-- Covers the two name tests, guard loads and comparisons, the two
optional links, their endpoint ports and the two writes in Router.attach.
The slots and direction pass through unchanged. -/
def readOutside (book : StationStore) (direction : Bool) (slots : Array ℕ)
    (a b : Word) (l r : Point) : TimeM ℕ (Option Router) := do
  TimeM.tick 24
  let .ptr low := a | return none
  let .ptr high := b | return none
  let some x := book low | return none
  let some y := book high | return none
  let some left := x.far book false l.1 | return none
  let some right := y.far book true r.1 | return none
  return some ⟨direction,slots,left.seed.origin.1,right.seed.origin.1,left.port,right.port⟩

theorem outside_ports {book : StationStore} {nameAt : Old → ℕ} {port : Old → EndPort}
    (line : StationLine book nameAt port whole) (d : Bool) (slots : Array ℕ)
    (w : Expanded part) {l r : Point} (reached : w.Reached l r)
    (gap : w.low.point.1<l.1 ∧ r.1<w.high.point.1) :
    let out := readOutside book d slots (.ptr (nameAt c)) (.ptr (nameAt e)) l r
    out.ret=some ⟨d,slots,w.low.point.1,w.high.point.1,port w.low,port w.high⟩ ∧ out.time=24 := by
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
  simp only [readOutside,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,hx.read_,hy.read_,foundL,
    foundR,TimeM.ret_pure,TimeM.time_pure,lo.seed.1,hi.seed.1,lo.port_,hi.port_,Nat.add_zero,and_self]

theorem read_local_guards (book : StationStore) (slots : Array ℕ) (k : Mem) (d : Bool) (l r : Point)
    {port : Old → EndPort} {nameAt : Old → ℕ} (line : StationLine book nameAt port whole)
    (hp : k.reg 60=.ptr (nameAt c)) (hq : k.reg 61=.ptr (nameAt e))
    (reached : patch.old.Reached l r) (gap : patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1)
    (first_ : ∀z : EqEnd, z.point.1≠l.1) (last_ : ∀z : EqEnd, z.point.1≠r.1)
    (short : patch.old.localPart.live.records.length≤26) :
    let found := nearStations book d slots (k.reg 60) (k.reg 61) l r
    let outside := readOutside book d slots (k.reg 60) (k.reg 61) l r
    (∃x outer, found.ret=some x ∧ outside.ret=some outer ∧
      x.head.Valid c ∧ List.Forall₂ StationSeed.Valid x.seeds part.live.records ∧
      Router.Narrows S T G outer x.route c.point.1 e.point.1 ∧
      outer=⟨d,slots,patch.low.point.1,patch.high.point.1,port patch.old.low,port patch.old.high⟩) ∧
    found.time+outside.time≤476 := by
  have len : part.live.records.length≤26 := by
    simp only [Expanded.localPart,Sites.append_records,List.length_append] at short
    omega
  rw [hp,hq,patch.lowColumn,patch.highColumn]
  obtain ⟨⟨input,hit,head,seeds,eq⟩,cost⟩ := load_near line d slots part l r len
  obtain ⟨ports,fee⟩ := outside_ports line d slots patch.old reached gap
  have narrow := near_route d slots port patch.old reached gap first_ last_
  refine ⟨⟨input,_,hit,ports,head,seeds,eq.symm ▸ narrow,rfl⟩,?_⟩
  rw [cost,fee]
  omega

end EqualityIndex
end DCH.Merger.Physical.PaperReplace
