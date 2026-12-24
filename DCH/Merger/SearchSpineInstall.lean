module

public import DCH.Merger.SearchSpineTables
public import DCH.Merger.SearchSpineRelease
public import DCH.Merger.SearchSpineMount
public import DCH.Merger.ExchangeBoundary
import Mathlib.Tactic

/-! The creation scan uses both clipped outputs of the initial
shortcut procedure and the actual merge output from list creation.
All fields are initialized without further geometric searches. -/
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

variable {at_ : ℝ} {ptr : Ref} {pins : Point → Ref}

variable {book : PinTables} {ps qs : List Point}

def LoadTables (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (ps qs : List Point) (g : Store) (book : PinTables) (work : ℕ) :=
  let front := rows ss
  let back := hook rev.blocks
  let l := packet front.ret
  let r := packet back.ret
  ∃zs time, Merge l.ret r.ret zs time ∧
    g=(Links.insert Links.empty none none zs).ret ∧
    let fill := emptyTables.write g zs ps qs
    book=fill.ret ∧
    work=front.time+back.time+(l.time+r.time+time+(Links.insert Links.empty none none zs).time+4)+4+
      fill.time

theorem mount_fields (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (bound : Exchange.Braced u w K) (vol : ArchiveSpace.volume ss rev ≤ 12*n)
    (size : ps.length+qs.length≤n)
    (left : ps=UpperChain (discretize T H)) (right : qs=UpperChain (discretize S K)) :
    ∃g book time,LoadTables ss rev ps qs g book time ∧ Resident g ss rev ∧
      Anchored ss rev book ∧ ∃t,Mount ss rev g t ∧ time≤t+600*n+12 := by
  obtain ⟨g,t,run,live⟩ := mount ss rev
  obtain ⟨xs,cv,valid⟩ := live
  have wide : u.point.1<w.point.1 := by
    obtain ⟨_,_,_,_,rfl,rfl,w,_⟩ := bound
    exact w.width
  have lt : Ascending ps := by
    rw [left]; exact (upperChain_increasing _).imp (fun h => h.le)
  have rt : Ascending qs := by
    rw [right]; exact (upperChain_increasing _).imp (fun h => h.le)
  have installed := initial_pins cv valid wide lt rt
    (fun z m _ => by rw [left,mem_upperChain,upperVertices,discretize_exact]; exact m)
    (fun z m _ => by rw [right,mem_upperChain,upperVertices,discretize_exact]; exact m)
  have fee := emptyTables.cost g xs ps qs
  have count := (count_le ss rev).trans vol
  rw [←cv.length] at count
  refine ⟨g,_,t+(emptyTables.write g xs ps qs).time,?_,⟨xs,cv,valid⟩,installed,t,run,?_⟩
  · obtain ⟨ticks,⟨zs,time,merged,created,charge⟩,total⟩ := run
    obtain ⟨_,same⟩ := merge (forward_sorted ss) (back_sorted (layout ss rev).sorted) cv.1.sorted cv.2
    rw [←ordinary ss,←(rows_read _).1,←(hook_read _).1,←(prepare _).1,←(prepare _).1] at same
    cases merged.unique same
    exact ⟨_,time,merged,created,rfl,by rw [total,charge]⟩
  · omega

end Spine
end DCH.Merger.ReversePatch
