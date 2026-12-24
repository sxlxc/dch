module

public import DCH.Merger.Machine.BridgeGeneralDepartures
public import DCH.Merger.Machine.BridgeSeedSeparation

/-! Settle the entire replacement bridge-search batch, including the
single optional search from the gap between horizontally disjoint input
chains. All runs share one physical pair of bypass directories. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical

theorem Origin.uses_saved {S T a b e L R} (origin : Origin e S T a b (savedLookups S T a b L R))
    {P : Finset (Point×Point)} (left : savedPairs L⊆P) (right : savedPairs R⊆P) : e.UsesTable P := by
  obtain ⟨p,rfl⟩ := origin.plan
  exact uses_restricted _ P _ _ left right rfl rfl

def gapMoves (gap : Option ExecutedSearch) := (gap.map (fun e => e.departed.toFinset)).getD ∅
def gapTime (gap : Option ExecutedSearch) := (gap.map (fun e => searchCost e.departed.length)).getD 0

theorem gap_budget (gap : Option ExecutedSearch) : gapTime gap ≤ searchCost 0+(gapMoves gap).card*(iteration.cost+2) := by
  cases gap with
  | none => simp [gapTime,gapMoves]
  | some e => simp only [gapTime,gapMoves,Option.map_some,Option.getD_some,List.toFinset_card_of_nodup e.departed_nodup];exact (searchCost_affine _).le

variable {I : Inputs} {d : Bool} {v : SpliceView} {fresh pre post : List Point}
local notation "J" => I.replace d v.old fresh
local notation "V" => List.toFinset (I.side d)
local notation "S" => List.toFinset (I.side (!d))
local notation "T" => List.toFinset (Inputs.side J d)

/-- Counted steps of every tagged search and of the optional gap search,
settled against the old and new stable point potentials. At most two
certified old incident records suffice. Neither the changed public
chain's length nor the number of departed points occurs on the right. -/
theorem general_search_budget (ok : I.Legal) (legal : LegalReplace I d v.old fresh) (h : v.Valid V T)
    (gone : v.old∉(J).points) (cut : I.visible=pre++v.old::post) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (dis : exclusive I) (newDis : exclusive J) (P : SeedPacket V S v.old) (bank : Bool→List Saved)
    (keys : ∀ g,savedPairs (bank g)=P.pairs v d g)
    (old new_ : Finset Point) (persist : PreservesSelections I J old new_) (csp : ℕ)
    (Z : Finset Tagged) (scheduled : Z⊆requests I J v.old) (run : Tagged→ExecutedSearch)
    (assigned : ∀ z∈Z,Assigned J z (run z).finish) (active : ∀ z∈Z,activeTag pre.getLast? post.head? z)
    (start : ∀ z∈Z,Launched J bank (run z))
    (gap : Option ExecutedSearch) (gapCall : ∀ e∈gap,Launched J bank e ∧ Needed I J post e.finish) :
    let k := 19*(iteration.cost+2)
    (∑ z∈Z,searchCost (run z).departed.length)+gapTime gap+bridgePotential J new_ csp*k ≤
      (2*fresh.length+21)*searchCost 0+(bridgePotential I old csp+fresh.length*(csp+4)+16)*k := by
  have sep (g) : GeometricallySeparated (savedPairs (bank g)) := keys g ▸ P.separated h (List.mem_toFinset.mpr legal.present) d g
  let tags := Z.biUnion (fun z => (run z).departed.toFinset)
  let D := tags ∪ gapMoves gap
  let points := P.edited v∪P.fixed
  have sub (g) : savedPairs (bank g)⊆points := keys g ▸ P.pairs_sub v d g
  have tables (z) (mem : z∈Z) : (run z).UsesTable points := by
    obtain ⟨rev,_,_,o,_⟩ := start z mem;exact o.uses_saved (sub rev) (sub (!rev))
  have raw := replacement_search_budget ok legal oldGP newGP dis newDis Z scheduled run assigned tables (by have := P.small v;change points.card≤12;exact this.trans (by decide))
  have tagged : tags.card≤D.card := Finset.card_le_card Finset.subset_union_left
  have one : (gapMoves gap).card≤D.card := Finset.card_le_card Finset.subset_union_right
  let unit := iteration.cost+2
  have first : (∑z∈Z,searchCost (run z).departed.length) ≤ (2*fresh.length+20)*searchCost 0+D.card*18*unit :=
    raw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right unit (Nat.mul_le_mul_right 18 tagged)) _)
  have extra : gapTime gap ≤ searchCost 0+D.card*unit := (gap_budget gap).trans (Nat.add_le_add_left (Nat.mul_le_mul_right unit one) _)
  have real (e : ExecutedSearch) (launched : Launched J bank e) (adj : Adjacent (upperVertices (J).points) e.finish.1 e.finish.2)
      (target : e.finish.2∈editedEnds I J post) {q} (move : q∈e.departed) :
      q∈fresh ∨ q∈P.corners v ∨ ∃ g,departureCredit I J g old new_ csp q := by
    obtain ⟨rev,a,b,orig,ev,ls,rt⟩ := launched
    exact orig.general_departures ok legal h gone cut oldGP newGP dis newDis P bank keys sep rev old new_ csp
      ev adj target ls rt move
  have allPaid (q) (outside : q∈D \ P.corners v) : q∈fresh ∨ ∃ g,departureCredit I J g old new_ csp q := by
    obtain ⟨m,away⟩ := Finset.mem_sdiff.mp outside
    have full : q∈fresh ∨ q∈P.corners v ∨ ∃ g,departureCredit I J g old new_ csp q := by
      rcases Finset.mem_union.mp m with tag|side
      · obtain ⟨z,hz,move⟩ := Finset.mem_biUnion.mp tag
        exact real (run z) (start z hz) (assigned z hz).1 ((activeTag_iff legal gone cut (assigned z hz)).mp (active z hz)) (List.mem_toFinset.mp move)
      · cases gap with
        | none => simp [gapMoves] at side
        | some e =>
          obtain ⟨launched,need⟩ := gapCall e rfl
          exact real e launched need.2.1 need.1 (List.mem_toFinset.mp (show q∈e.departed.toFinset from side))
    exact full.imp_right (fun h => h.resolve_left away)
  have money := settle_departures legal newDis persist csp _ allPaid
  have diff := Finset.card_sdiff_add_card_inter D (P.corners v)
  have quota := (Finset.card_le_card (Finset.inter_subset_right : D∩P.corners v⊆P.corners v)).trans (P.corner_count v)
  have net : bridgePotential J new_ csp+D.card≤bridgePotential I old csp+fresh.length*(csp+4)+16 := by omega
  dsimp only
  calc
    _ ≤ (2*fresh.length+20)*searchCost 0+D.card*18*unit+(searchCost 0+D.card*unit)+bridgePotential J new_ csp*(19*unit) :=
      Nat.add_le_add_right (Nat.add_le_add first extra) _
    _ = (2*fresh.length+21)*searchCost 0+(bridgePotential J new_ csp+D.card)*(19*unit) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ net) _

end DCH.Merger.Physical.BridgeCode
