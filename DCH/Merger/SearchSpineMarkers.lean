module

public import DCH.Merger.SearchSpineMarker
import Mathlib.Tactic

/-! The bounded walk over the working guards has exactly the
marker semantics of the projected crossing list. -/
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

theorem marker_walk (s : Sites table i j) (x : ℝ) (pos : 0<den)
    (hops : (i::s.records).IsChain (Adjacent g b))
    (labels : ∀q∈crossingPoints s, ids (atGuard b q)=(pub q).addr)
    (lights : ∀e∈i::s.records,(probe g (address b e)).ret=some (signal e))
    (cap : s.records.length<fuel) :
    (findMarker g ids (x*den) den (address b j) fuel (address b i)).ret=
      some (firstAt x (columnsOf pub (i::s.records))) := by
  induction s generalizing fuel with
  | done i =>
    have take_ := lookup_cons i [] x pos (ids:=ids) (pub:=pub) (b:=b) (fun q h =>
      labels _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,h⟩))
    cases fuel with
    | zero => omega
    | succ n =>
      have light := lights _ List.mem_cons_self
      by_cases hit_ : (signal i).crossing=true ∧ x*den=(signal i).left*den <;>
        simp only [hit_,true_and,Sites.records,take_,findMarker,TimeM.ret_bind,TimeM.ret_pure,light,
        ↓reduceIte,hitsColumn]
      rfl
  | @step a c e cell rest ih =>
    have take_ := lookup_cons a (c::rest.records) x pos (ids:=ids) (pub:=pub) (b:=b)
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
      by_cases hit_ : (signal a).crossing=true ∧ x*den=(signal a).left*den <;>
        simp only [hit_,true_and,Sites.records,take_,findMarker,TimeM.ret_bind,TimeM.ret_pure,light,
        ne,↓reduceIte,hitsColumn,one.1,later]

theorem LocalLabels (part : ss.Local i j) (labels : Labelled ss ids pub) :
    ∀q∈crossingPoints part.live, ids (atGuard w.point q)=(pub q).addr := by
  intro q m
  obtain ⟨z,mz,e⟩ := List.mem_filterMap.mp m
  exact labels _ (List.mem_filterMap.mpr ⟨z,(ss.index _).mp (Stations.interval_member part mz),e⟩)

theorem Resident.markers (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (labels : Labelled ss ids pub) (x : ℝ) (pos : 0<den) :
    let run := findMarker g ids (x*den) den (address w.point j) 27 (address w.point i)
    run.ret=some (firstAt x (columnsOf pub (i::part.live.records))) ∧ run.time≤379 := by
  have wide := part.before.order.trans_lt (fr.width.trans_le part.after.order)
  have diff : u≠w := fun eq => wide.ne (congrArg (fun e : End => e.point.1) eq)
  have bound := part.station_bound fr.edit fr.left fr.right fr.first fr.last fr.cuts
    fr.oldGP fr.oldDis fr.separate
  exact ⟨marker_walk _ x pos (live.adjacent fr shown) (LocalLabels part labels)
    (fun _ m => live.probe diff ((ss.index _).mp (Stations.interval_member part m))) (by omega),
    findMarker_time _ _ _ _ _ _ 27⟩

end Spine
end DCH.Merger.ReversePatch
