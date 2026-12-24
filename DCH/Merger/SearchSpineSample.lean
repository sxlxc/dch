module

public import DCH.Merger.SearchSpineSeated
public import DCH.Merger.Machine.ReplaceBindCrossings
public import DCH.Merger.Machine.LostEqualityRekey
import Mathlib.Tactic

/-! Read the endpoint and the stationary pointer from a shared guard. A crossing carries the public marker and a reference back to the guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {e : EdgeEquality S T H} {g : Store} {i j : SiteEnd S T H}
  {cache : Cache} {d : Bool} {pos : Point → ℕ} {seed : StationSeed}
  {frame : EndRow} {ref₀ : Ref}

open PointerMachine
variable {pub faces : Point → EndRow} {ids : Markers} {sel : Point → ℕ}
  {book : StationStore} {nameAt : SiteEnd S T H → ℕ} {port : SiteEnd S T H → EndPort}

def sharedOwners (pub : Point → EndRow) (q : Point) : OwnerPair :=
  let a := (pub q).addr
  ⟨a,a,a⟩

/-- At the right sentinel the header supplies the endpoint. The left
shell of the stored stationary edge is the scan's cursor at a crossing.
The last pointer of the port is the guard itself, in the naming scheme
of the second phase. -/
def sample (g : Store) (cache : Cache) (ids : Markers) (b : Point)
    (pos sel : Point → ℕ) (faces : Point → EndRow) (ptr : Ref) :
    TimeM ℕ (Option StationSeed × EndPort) := do
  let lamp ← probe g ptr
  TimeM.tick 8
  let q := ptr.getD b
  if lamp.any Signal.crossing then
    let seed := (cache.edges.fixed ptr).pair.map fun pair =>
      (⟨q,pos pair.1,false⟩ : StationSeed)
    return (seed,⟨ids ptr,.ptr (ids ptr),.ptr (faces q).addr⟩)
  else
    return (some ⟨q,pos q,true⟩,⟨sel q,.nil,.nil⟩)

def project (g : Store) (cache : Cache) (ids : Markers) (b : Point)
    (pos sel : Point → ℕ) (faces : Point → EndRow) : Leads :=
  let field := fun ptr => (sample g cache ids b pos sel faces ptr).ret
  ⟨fun ptr => (field ptr).1,fun ptr => (field ptr).2⟩

theorem sample_time (ptr : Ref) :
    (sample g cache ids b pos sel faces ptr).time=14 := by
  simp only [sample,TimeM.time_bind,probe_time,TimeM.time_tick]
  split <;> rfl

theorem atGuard_point (b q : Point) : (atGuard b q).getD b=q := by
  by_cases same : q=b <;> simp [atGuard,same]

theorem braced_ne (ok : Exchange.Ready ss rev) : u≠w := by
  obtain ⟨_,_,_,_,rfl,rfl,strip,_⟩ := ok.boundaries
  exact fun eq => strip.width.ne (congrArg (fun z : SiteEnd S T H => z.point.1) eq)


theorem sample_read (ok : Exchange.Ready ss rev) (live : Resident g ss rev)
    (seen : Labelled ss ids pub) (stored : Cached d g cache ss rev)
    (rank : Ranks S pos) (m : i∈u::ss.records) (valid : seed.Valid i)
    (sel : Point→ℕ) (faces : Point→EndRow) :
    (sample g cache ids w.point pos sel faces (address w.point i)).ret=
      (some seed,endPort (guardOf d sel (sharedOwners pub)) (publicEvent (sharedOwners pub)) faces i) := by
  have rd := live.probe (braced_ne ok) m
  simp only [sample,address,TimeM.ret_bind,rd,atGuard_point]
  cases i with
  | selected c =>
    rw [rank.chosen valid]
    rfl
  | equality e =>
    have mem := crossed_first ok e
    obtain ⟨l,r,paired,exact_⟩ := rank.crossing (stored.paired _ mem).2 valid
    let ptr := atGuard w.point e.point
    change ((cache.edges.fixed ptr).pair.map (fun pair => (⟨e.point,pos pair.1,false⟩ : StationSeed)),
      (⟨ids ptr,.ptr (ids ptr),.ptr (faces e.point).addr⟩ : EndPort))=_
    unfold ptr
    rw [paired,exact_,seen _ mem]
    cases d <;> rfl

end Spine
end DCH.Merger.ReversePatch
