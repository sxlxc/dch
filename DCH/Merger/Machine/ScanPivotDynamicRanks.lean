module

public import DCH.Merger.Machine.ScanPivotDynamicCentral
import Mathlib.Tactic

/-! Translate the published flat search tape to exact queue order. If neither margin extends inward, the rank identities select precisely the exterior blocks before and after the edited window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open Exchange ReversePatch Reestablish
variable {table : CandidateTable S} {V : Finset Point} {H : Finset Shortcut}
  {prior : CandidateTable T} {next : CandidateTable V}
  {blocks : List (HeldSegment T G table)} {v : SpliceView}
  {a b : SiteEnd S T G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=H) prior hist.bands}
  {core rest : List (HeldSegment S H next)}

theorem keys_of_cells {rows : HeldSites table p q} :
    (Exchange.stored rows).map Key=ReverseWing.tokens rows := by
  induction rows with
  | done => rfl
  | step cell _ ih => rw [Exchange.stored,List.map_cons,ih];rfl

theorem flat_keys (blocks : List (HeldSegment T G table)) :
    (flattened blocks).map Key=flat blocks := by
  rw [flattened,List.map_flatMap]
  simp only [keys_of_cells,flat]

theorem sectors (s : Sites table a b) (r : Opposite (K:=H) prior s.bands)
    (x : HeldSegment S H prior) (mem : x∈r.blocks) :
    a.point.1≤x.a.point.1 ∧ x.b.point.1≤b.point.1 := by
  induction s with
  | done => cases r;cases mem
  | step c tail ih =>
    have le := c.width.le
    cases c with
    | forward =>
      cases r with
      | forward _ _ more =>
        obtain ⟨l,u⟩ := ih more mem
        exact ⟨le.trans l,u⟩
    | reverse =>
      cases r with
      | reverse _ _ i j first last cells more =>
        rcases List.mem_cons.mp mem with rfl|later
        · change _≤ i.point.1 ∧ j.point.1≤_
          rw [first,last]
          exact ⟨le_rfl,tail.order⟩
        · obtain ⟨l,u⟩ := ih more later
          exact ⟨le.trans l,u⟩

theorem ranked (run : Ranked v p.point q.point old.blocks core rest part.before.spans part.after.spans)
    (l : inward v false p.point=false) (r : inward v true q.point=false) :
    ∃(front : Opposite (K:=H) prior part.before.bands) (mid : Opposite (K:=H) prior part.live.bands)
      (back : Opposite (K:=H) prior part.after.bands),
      old.blocks=front.blocks++(mid.blocks++back.blocks) ∧
      Historical.Published front.blocks back.blocks core rest := by
  obtain ⟨a',b',⟨m,eq,_⟩,published,left,right⟩ := run
  obtain ⟨front,mid,back,all,_⟩ := part.cut_archive old
  rw [l,part.before.spans_blocks front] at left
  rw [r,part.after.spans_blocks back] at right
  obtain ⟨head,tail⟩ := List.append_inj (all.symm.trans eq) left
  have last : back.blocks=b' := List.append_inj_right' tail (by simpa using right)
  exact ⟨_,_,_,all,by rw [head,last];exact published⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
