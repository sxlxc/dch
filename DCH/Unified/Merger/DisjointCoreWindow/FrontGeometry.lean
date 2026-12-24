module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontMarks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open DisjointCoreTwoPhase Overlay Historical Filter
variable {S V T : Finset Point} {H L : Finset Shortcut}

private theorem count {tab : CandidateTable S} {a b : SiteEnd S V H} (sites : Sites tab a b) :
    sites.bands.length = sites.cuts.length := by
  induction sites with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem small (model : ArchiveWindow S V T H L) : model.part.live.bands.length ≤ 24 := by
  have f := model.fringe
  have gp : GeneralPosition (V ∪ S : Finset Point) := by rw [Finset.union_comm];exact f.oldGP
  rw [count]
  exact model.part.live.twenty_four f.edit f.left f.right _ _ model.part.indexed
    f.first.guardCase (f.last.guardCase.imp_right fun h => neg_le_neg_iff.mp h)
    f.cuts gp f.oldDis.symm f.separate f.apart

/-- Conditions at the input of the cursor scan, expressed with the old
site list. The output list and output heap are determined by the machine. -/
structure Alignment (τ : Params) (I J : Inputs) (K G : Finset Point) (d : Bool)
    (p : Point) (xs : List Point) (flip : Bool) (data : Data) (s : Mem) (zs : List SiteData) where
  model : ArchiveWindow ((painted τ J G).side d).toFinset
    ((painted τ I K).side (!d)).toFinset ((painted τ J G).side (!d)).toFinset
    (data.family τ (!d)) (data.family τ d)
  stationary : (painted τ I K).side d = (painted τ J G).side d
  old : model.view.old = TieBookWrapper.winner τ I K p
  fresh : model.view.fresh = (packet flip (!d) xs).map (TaggedPoint.eval τ)
  colors : JoinedColors model.part.live zs
  faces : List.Forall₂ (OpenBand τ ((painted τ J G).side (!d)).toFinset) model.part.live.bands zs
  cursors : Staged (ends s) (data.lane (!d)) ((painted τ J G).side (!d)).toFinset
    32 model.part.live.bands
  covers : ∀ u ∈ (painted τ J G).equalities \ (painted τ I K).equalities,
    u.1 ∈ Set.Icc model.p.point.1 model.q.point.1

variable {s t : Mem} {data : Data} {zs ys : List SiteData}
  {m : ℕ} {d flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {gone : Finset ℕ} {τ : Params}

theorem Alignment.realize (model : Alignment τ I J K G d p xs flip data s zs)
    (batch : Batch t.heap (ends s) 32 zs ys m gone) :
    ∃ w : GeometricWindow τ I J K G d p xs flip data ys, w.opening = t.heap ∧
      w.model.part.live.bands = model.model.part.live.bands := by
  have rows := batch.aligned model.cursors model.faces
  exact ⟨⟨model.model,model.stationary,model.old,model.fresh,t.heap,
    batch.history model.colors rows,rows,model.covers⟩,rfl,rfl⟩

theorem Alignment.size (model : Alignment τ I J K G d p xs flip data s zs)
    (batch : Batch t.heap (ends s) 32 zs ys m gone) :
    1 ≤ ys.length ∧ ys.length ≤ 24 := by
  rw [← (batch.aligned model.cursors model.faces).length_eq]
  exact ⟨List.length_pos_iff.mpr model.model.nonempty,small model.model⟩

end DCH.Unified.Merger.DisjointCoreWindow.Opening
