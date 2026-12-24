module

public import DCH.Merger.Machine.ScanPivotDynamicNeighborCache
public import DCH.Merger.Machine.ScanPivotJoinSource
import Mathlib.Tactic

/-! Numeric replays after an edit inspect the current candidate rows. Exactly two addresses need corrections, recovered once from the registers of that same splice. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open CandidateWindow
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {p : Point} {L : List Point} {handle : ℕ} {reuse : Point → Option ℕ}
  {lo hi : Point} {ans : CallResult (Model U d X)} {c : Corrections}

def Cached (w : Model I d X) (handle : ℕ) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (c : Corrections) : Prop :=
  ∃t m, SourceRun w.source.heap d handle L reuse t m ∧
    (recover m p).ret=some c ∧ (recover m p).time=34

def Reflects (w : Model I d X) (p : Point) (z : Model U d X) (c : Corrections) :=
  ∀i∈layout w d, (∀r,decode w.source.heap i=some r → r.point≠p) →
    c.load (decode z.source.heap) i=decode w.source.heap i

theorem replay_cache (prior : w.Valid) (after : ans.state.Valid)
    (read_ : CandidateRead.Delivered w handle lo p hi L reuse ans) :
    ∃c,Cached w handle p L reuse c ∧ Reflects w p ans.state c := by
  obtain ⟨t,m,run,edit,_⟩ := read_
  have old := (Junction.stored prior).2
  obtain ⟨_,first,last,same⟩ := with_cache edit old.segment.unique old.labels
    (Junction.stored after).2.labels
  exact ⟨_,⟨t,m,run,first,last⟩,same⟩

def test (c : Corrections) (h : Storage) (red blue : Option Point) : Ptr → Bool × Bool
  | .start => (true,false)
  | .high => (false,true)
  | .cell i => ((c.load (decode h) i).map (fun r => color r red blue)).getD (false,false)

theorem marks_of_cache {z : Model U d X} (cache : Reflects w p z c)
    {T : Finset Point} {G : Finset Shortcut} {a b : SiteEnd (I.side d).toFinset T G}
    (arc : Archived w.other a b)
    (prior : w.Valid) (avoid : p∉arc.saved.rows.items.map SiteInput.p) :
    Marks arc.saved.rows.size (row (segmentOf (layout w d) arc.saved.rows))
      (test c z.source.heap a.redExit b.blueExit) arc.saved.old := by
  have win := (Junction.stored prior).2.slice arc.frame.backing
  have h := win.marks arc.valid.2.2.1
  intro i le
  refine Eq.trans ?_ (h i le)
  cases i with
  | zero => rfl
  | succ i =>
    rcases lt_or_ge i arc.saved.rows.size with lt|ge
    · obtain ⟨u,eq,live,_⟩ := win.read lt
      have mem : u∈layout w d := by
        have pos : i<(segmentOf (layout w d) arc.saved.rows).length := by rw [win.length];exact lt
        rw [row_real pos] at eq
        rw [←Ptr.cell.inj eq]
        exact List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem pos))
      have safe : ∀r,decode w.source.heap u=some r → r.point≠p := by
        intro r same
        obtain rfl := Option.some.inj (same.symm.trans live)
        intro e
        apply avoid
        exact List.mem_map.mpr ⟨arc.saved.rows.get i lt,by rw [←arc.saved.rows.atIndex i lt];exact List.getElem_mem _,e⟩
      rw [eq,test,evaluate,cache u mem safe]
    · rw [show i=(segmentOf (layout w d) arc.saved.rows).length by rw [win.length];omega,row_final]
      rfl

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
