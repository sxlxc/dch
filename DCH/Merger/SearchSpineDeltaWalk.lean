module

public import DCH.Merger.SearchSpineInterior
import Mathlib.Tactic

/-! Copy public handles from the old guard interval before its links are cut. Keep a single null position for each selected vertex until the endpoint tests have run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine CertificateEventDelta
variable {ids : Markers} {pub : Point → EndRow} {pt : Point} {den : ℝ}


def readInterval (g : Store) (ids : Markers) (stop : Ref) :
    ℕ → Ref → TimeM ℕ (List (Option ℕ))
  | 0,_ => do TimeM.tick 1; return []
  | f+1,ptr => do
    let tag ← probe g ptr
    TimeM.tick 8
    let some s := tag | return []
    let word := if s.crossing then some (ids ptr) else none
    if ptr=stop then return [word]
    let rest ← readInterval g ids stop f (g.next ptr)
    return word::rest

theorem interval_cost (g : Store) (ids : Markers) (stop ptr : Ref) (fuel : ℕ) :
    (readInterval g ids stop fuel ptr).time≤14*fuel+1 := by
  induction fuel generalizing ptr with
  | zero => exact le_rfl
  | succ f ih =>
    have bound := ih (g.next ptr)
    simp only [readInterval,TimeM.time_bind,probe_time,TimeM.time_tick]
    split
    · split <;> simp only [TimeM.time_bind,TimeM.time_pure] <;> omega
    · simp only [TimeM.time_pure]; omega

def cellMarker (pub : Point → EndRow) (i : End) :=
  (crossingOf (ownerKey i)).map fun z => (pub z).addr

theorem read_marker (i : End) (hit : ∀q∈crossingOf (ownerKey i),ids (atGuard b q)=(pub q).addr) :
    (if (signal i).crossing then some (ids (address b i)) else none)=cellMarker pub i := by
  cases i with
  | selected => rfl
  | equality e => exact congrArg some (hit e.point rfl)

theorem read_interval (s : Sites table i j)
    (hops : (i::s.records).IsChain (Adjacent g b))
    (labels : ∀q∈crossingPoints s, ids (atGuard b q)=(pub q).addr)
    (lights : ∀e∈i::s.records,(probe g (address b e)).ret=some (signal e))
    (cap : s.records.length<fuel) :
    (readInterval g ids (address b j) fuel (address b i)).ret=
      (i::s.records).map (cellMarker pub) := by
  induction s generalizing fuel with
  | done i =>
    have take_ := read_marker i (ids:=ids) (pub:=pub) (b:=b) (fun q h =>
      labels _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,h⟩))
    cases fuel with
    | zero => omega
    | succ n =>
      have light := lights _ List.mem_cons_self
      simp only [Sites.records,readInterval,TimeM.ret_bind,TimeM.ret_pure,light,
        ↓reduceIte,take_,List.map_cons,List.map_nil]
  | @step a c e cell rest ih =>
    have take_ := read_marker a (ids:=ids) (pub:=pub) (b:=b)
      (fun q h => labels _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,h⟩))
    have sub : ∀q∈crossingPoints rest,ids (atGuard b q)=(pub q).addr := by
      intro q m
      obtain ⟨r,h,k⟩ := List.mem_filterMap.mp m
      exact labels _ (List.mem_filterMap.mpr ⟨r,.tail _ h,k⟩)
    have ne : address b a≠address b e := fun eq =>
      (cell.width.trans_le rest.order).ne (congrArg (fun z : End => z.point.1) (address_inj _ eq))
    obtain ⟨one,next⟩ := List.isChain_cons_cons.mp hops
    cases fuel with
    | zero => omega
    | succ n =>
      have later := ih next sub (fun e m => lights _ (.tail _ m))
        (fuel:=n) (by simpa [Sites.records] using cap)
      have light := lights _ List.mem_cons_self
      simp only [Sites.records,readInterval,TimeM.ret_bind,TimeM.ret_pure,light,
        ne,↓reduceIte,take_,one.1,later,List.map_cons]

end Spine
end DCH.Merger.ReversePatch
