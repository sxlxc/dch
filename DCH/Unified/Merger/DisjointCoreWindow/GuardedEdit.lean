module
public import DCH.Unified.Merger.DisjointCoreWindow.StationaryFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue RetireQueue Filter TaggedLane
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreTwoPhase (WindowData SearchBracket saved)

def guardedEditRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) (editRetireRoutine flip) (SearchBounds.setup.toRoutine (win 8))

/-- The physical and historical state before reopening the stationary splitters. -/
structure GuardedEdit (r : ℕ) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (v y t : Store R_win 10) : Prop where
  edit : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v y
  station : Stationary x data r b a lo hi zs f v y t
  retirement : ∃ mid, (RetireQueue.stage b).Runs y mid
    (fixedCost + archiveReserve (side zs b) + 39) y.size ∧
    Stationary x data r b a lo hi zs f v y mid ∧ t.heap = mid.heap
  names : ∀ q ∈ I.visible, q ≠ p → u' q = u q
  paths : ∀ d, (data.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ q ∈ data.lane d, Live t.heap q
  guards : ∀ᶠ τ in levels, History.Bracketed τ I J K G b flip p xs x a lo hi
  fences : ∀ i : Fin 10, 4 ≤ i.val → i.val ≤ 7 →
    saved (SearchBounds.phaseView t) (DisjointCoreTwoPhase.Emit.source i) = .nil
  splice : ∃ d : WindowData, d.lane = data.lane ∧ d.exteriorSites = data.archive ∧
    d.windowSites = side zs (!b) ∧
    Waiting (SearchBounds.phaseView t) d J G (x.reserve - archiveReserve (side zs b)) ∧
    d.head = t.reg (Handoff.cell 33) ∧
    (∃ k, Split t.heap k (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
      ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr)) ∧
    ∃ br : SearchBracket d, SearchBounds.Full br ∧ br.Stored t.heap ∧ br.fence.cut t.heap = t.heap

private theorem withSetup {w a z n l r c : ℕ}
    (h : w + l + r + c ≤ z + a * (1+n)) :
    w + 1 + 7 + l + r + c ≤ z + (a + 8) * (1+n) := by
  rw [Nat.add_mul]
  omega

variable {D : Directory} {s : Store R_win 10} {r cost : ℕ} {I J : Inputs}
  {K G : Finset Point} {u : Name} {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap}

theorem guardedEditRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t w v y x data a lo hi zs u', (guardedEditRoutine flip).Runs s t w
      (C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) ∧
      GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v y t ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46 + 8) * (1+xs.length) := by
  obtain ⟨m,w,v,y,x,data,a,lo,hi,zs,u',one,out,retire,st,pay⟩ :=
    editRetireRoutine_runs rep fixed edit part cur root input
  obtain ⟨t,two,rd⟩ := SearchBounds.setup_runs m
  have done := st.setup rd
  exact ⟨t,w+1+7,v,y,x,data,a,lo,hi,zs,u',
    (Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
    ⟨out,done,⟨m,retire,st,rd.heap⟩,fun _ mem ne => (out.routed.names.survivor _ mem ne).1,done.paths out,
      History.bracketed out edit,rd.bounds,done.waiting out edit⟩,withSetup pay⟩

end DCH.Unified.Merger.DisjointCoreWindow
