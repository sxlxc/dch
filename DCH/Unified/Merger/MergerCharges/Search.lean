module

public import DCH.Unified.Merger.MergerCharges.Archive
public import DCH.Unified.Merger.MergerReplace.Renew
public import DCH.Merger.Machine.BridgeGeneralDepartures
public import DCH.Merger.Machine.BridgeSeedSeparation

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands Update BypassTable Filter PerturbCmp
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

variable {r : SearchResult}

/-- Departures are distinct indices. A matched execution also makes
their geometric images distinct, including after a bypass. -/
theorem search_agrees {e : Update.Edit} {q : Query} {pool : Finset Point} {s h v}
    (ready : q.Ready pool s) (found : Found e q h v r) :
    ∀ᶠ t in levels, ∀ walk : ExecutedSearch,
      q.A.MatchesAt t walk.A → q.B.MatchesAt t walk.B → q.z.denomNeZero t →
      walk.z = q.z.evalX t → walk.jumps = q.jump → walk.start = q.start →
      walk.result = r := by
  filter_upwards [SymbolicBridgeSearch.symBridgeLoop_agrees pool q.A q.B q.z
    ready.ap ready.bp ready.zp] with t agree
  intro walk a b den z jump start
  have valid := walk.valid
  rw [a.length_eq,b.length_eq,start] at valid
  have x := walk.left
  have y := walk.right
  rw [z] at x y
  have same := agree walk.A walk.B a b x y den q.jump walk.goal (q.start.size+1) q.start valid
  have run := walk.result_spec.1
  rw [z,jump,start] at run
  exact Option.some.inj (run.symm.trans (same.symm.trans found.hit))

/-- A pointwise interface for tagged or native searches. Multiple names
for a boundary point can be included explicitly in exceptions. -/
def Located (I K : Inputs) (L : List Point) (old new : Finset Point)
    (r : SearchResult) (exceptions : ℕ) : Prop :=
  ∃ (walk : ExecutedSearch) (corners : Finset Point), walk.result = r ∧
    corners.card ≤ exceptions ∧
    ∀ x ∈ walk.departed, x ∈ L ∨ x ∈ corners ∨ ∃ g, departureCredit I K g old new factor x

theorem Located.bound {K : Inputs} {c : ℕ} (loc : Located I K L old new r c) :
    r.departures.length ≤ L.length + c + count I K L old new := by
  obtain ⟨walk,corners,rfl,small,point⟩ := loc
  let xs := walk.departed
  have len : xs.length = walk.result.departures.length := List.length_map ..
  have nd := walk.departed_nodup
  let A := drops I K L old new false
  let B := drops I K L old new true
  have sub : xs.toFinset ⊆ (L.toFinset ∪ corners) ∪ (A ∪ B) := by
    intro x m
    by_cases fresh : x ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr fresh))
    rcases (point _ (List.mem_toFinset.mp m)).resolve_left fresh with edge | ⟨g,fall⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ edge)
    apply Finset.mem_union_right
    cases g
    · exact Finset.mem_union_left _ (mem_drops.mpr ⟨fresh,fall⟩)
    · exact Finset.mem_union_right _ (mem_drops.mpr ⟨fresh,fall⟩)
  rw [← len, ← List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) small))
    (Finset.card_union_le ..)))

section
variable {v : SpliceView} {pre post : List Point}
local notation "Y" => I.replace side v.old L

/-- Discharge the saved-bypass and damaged-edge cases with the actual
incident packet. No bound on the number of movements is assumed. -/
theorem native_departures (legal : I.Legal) (edit : LegalReplace I side v.old L)
    (view : v.Valid (I.side side).toFinset ((Y).side side).toFinset)
    (gone : v.old ∉ (Y).points) (cut : I.visible = pre ++ v.old :: post)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (Y).points)
    (dis : exclusive I) (dis' : exclusive Y)
    (packet : SeedPacket (I.side side).toFinset (I.side (!side)).toFinset v.old)
    (table : Bool → List Saved)
    (keys : ∀ g, savedPairs (table g) = packet.pairs v side g)
    {walk : ExecutedSearch} (call : Launched Y table walk)
    (edge : Adjacent (upperVertices (Y).points) walk.finish.1 walk.finish.2)
    (target : walk.finish.2 ∈ editedEnds I Y post) (same : walk.result = r)
    (old new : Finset Point) : Located I Y L old new r 16 := by
  obtain ⟨rev,_,_,origin,ev,left,right⟩ := call
  have sep (g) : GeometricallySeparated (savedPairs (table g)) := by
    rw [keys]
    exact packet.separated view (List.mem_toFinset.mpr edit.present) side g
  refine ⟨walk,packet.corners v,same,packet.corner_count v,?_⟩
  exact fun _ m => origin.general_departures legal edit view gone cut gp gp' dis dis'
    packet table keys sep rev old new factor ev edge target left right m

end

end DCH.Unified.Merger.MergerCharges
