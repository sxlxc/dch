module

public import DCH.Merger.CreateForwardInstall
public import DCH.Merger.Machine.CreateCutFields
import Mathlib.Tactic

/-! Charge the endpoint labels, terminal header, shell and payload reads at every encountered shortcut. The clipped cursor and the extent traversal are each used once. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts MarkerRead Historical

/-- In addition to the block allocation, charge both terminal reads,
the two cutting incidences, both endpoint payloads, the source successor,
the optional middle payload and the coordinate and tag comparisons. -/
def onHeap {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (edge : Fields) (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (rows : List MarkerRead.Row) :
    TimeM ℕ LinkResult := do
  let us ← narrow a b rows
  let buf := cur.collect a b
  TimeM.tick (8*buf.work)
  let mid ← CreateShortcuts.trace edge a (fromBuffer buf)
  TimeM.tick (64*mid.length)
  let out ← body mid (samples heap root get) us buf.middle
  let fields ← patchLinks edge mid out.2
  pure (out,fields)

theorem onHeap_cost {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (edge : Fields) (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (rows : List MarkerRead.Row) :
    let out := onHeap a b cur edge heap root get rows
    let simple := installForward a b cur edge (samples heap root get) rows
    let buf := cur.collect a b
    let old := (CreateShortcuts.trace edge a (fromBuffer buf)).ret
    out.ret=simple.ret ∧ out.time=simple.time+64*old.length ∧ old.length≤buf.middle.length+1 := by
  have count (buf : Reestablish.Buffer) :
      (CreateShortcuts.trace edge a (fromBuffer buf)).ret.length≤buf.middle.length+1 := by
    rw [(trace_cost ..).1]
    apply (List.length_filterMap_le ..).trans
    rw [fromBuffer,List.length_append]
    have : buf.previous.toList.length≤1 := Option.length_toList_le
    omega
  refine ⟨?_,?_,count _⟩
  · simp [onHeap,installForward,place]
  · simp only [onHeap,installForward,place,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
    omega

variable {a b : ℝ} {S V : Finset Point} {K M : Finset Shortcut}
  {tab : CandidateTable S} {oldTab : CandidateTable V} {v : SpliceView} {l r : Point}
  {left right i j : SiteEnd S V H} {all_ : Sites tab left right} {part : all_.Local i j}
  {prior : Opposite (K:=K) oldTab all_.bands} {lo hi : SiteEnd S T H}
  {after_ : Sites tab lo hi} {n : ℕ} {labels : List EdgeNames} {edge : Fields}

theorem from_labels (h : FringeInput part prior v l r T) (patch : ArchivePatch part after_ n)
    (cur : Reestablish.Cursor (UpperChain (discretize T H)) v.old.1)
    (eq : clippedRegion (upperClosure T) M=clippedRegion (upperClosure T) H)
    (index : Extents T M old) (inc : Incidences old edge)
    (active : ∀s∈M,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (M : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (tag : Tags xs (UpperChain (discretize T H)) labels get)
    (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T) :
    let out := onHeap i.toRight.1 j.toLeft.1 cur edge heap root get patch.window.live.scanRows
    patch.Installed eq old out.ret ∧
    out.time≤4764*v.fresh.length+306*patch.window.live.records.length+42232 := by
  have jumps := tag.jump_table path points eq index (fun g m => (active _ m).1) sep
  obtain ⟨good,cost⟩ := h.install patch eq index jumps inc cur active sep
  obtain ⟨same,work,len⟩ := onHeap_cost i.toRight.1 j.toLeft.1 cur edge heap root get patch.window.live.scanRows
  have size := (cursor_read cur (Ioo_subset_Icc_self h.guard_span)).2.2.1
  have := h.guard_columns
  exact ⟨same.symm ▸ good,by omega⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
