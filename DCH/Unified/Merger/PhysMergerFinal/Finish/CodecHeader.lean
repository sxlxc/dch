module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFrames
import Mathlib.Tactic

/-! The splice preserves the header and the incident table domain. In particular the hidden pivot cannot change the first vertex of a lane or of the union hull. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Stock.root_free : root ∉ y.all.map Loc.addr := by
  have nd := stk.unique (ll:=none) (rr:=none) (stream:=[])
  intro m
  exact (List.nodup_cons.mp nd).1 (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ m))))

theorem Stock.non_owner (m : i = root ∨ i ∈ laneIds y) :
    ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr := by
  have nd := stk.unique (ll:=none) (rr:=none) (stream:=[])
  rw [Data.ids,both_ids] at nd
  obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
  intro o mo eq
  have mem := owner_in mo
  rcases m with rfl|n
  · exact head (List.mem_append_right _ (eq.symm ▸ mem))
  exact (List.nodup_append.mp tail).2.2 _ (List.mem_append_left _ n) _ mem eq

include pro in
theorem Stock.records (tbl : Table y tab seat os (dressed ll rr done_)) (mv : v ∈ y.all) :
    (finalHeap win D I J G u' p q).lookup (seat v).addr = some (incidentRow (seat v)) := by
  obtain ⟨head,off⟩ := stk.index_ip mv
  rw [tbl.addr,pro.outside off head]
  exact tbl.read _ mv

include w pro
omit stk in
theorem Repaired.top :
    win.head = DisjointCore.front ((Codec.candidate x y ll rr stream).hull.map Loc.addr) := by
  obtain ⟨l,r,before,after⟩ := pro.rim.2.2.1
  rw [w.window.top,before,after]
  cases l with
  | cons => rfl
  | nil =>
    obtain ⟨xs,ys,eq⟩ := w.window.old
    rw [before,List.nil_append] at eq
    obtain ⟨_,_,_,live,_⟩ := w.prepared.inside.layout.physical
    have nd := live.graph.simple
    rw [before,List.nil_append] at nd
    have idx : (xs ++ win.pre :: u p :: win.post :: ys).idxOf (u p) = xs.length + 1 := by
      have ne : u p ∉ xs ++ [win.pre] := by
        rw [eq] at nd
        have e : xs ++ win.pre :: u p :: win.post :: ys = (xs ++ [win.pre]) ++ u p :: win.post :: ys := by simp
        rw [e] at nd
        exact fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
      rw [show xs ++ win.pre :: u p :: win.post :: ys = (xs ++ [win.pre]) ++ u p :: win.post :: ys by simp,
        List.idxOf_append_of_notMem ne]
      simp
    rw [←eq,List.idxOf_cons_self] at idx
    omega

theorem Repaired.header :
    (finalHeap win D I J G u' p q).lookup root =
      some (headerRow (Codec.candidate x y ll rr stream)) := by
  have safe := stk.root_free
  have m : root ∈ (Codec.candidate x y ll rr stream).ids root := List.mem_cons_self
  have old := w.prepared.inside.layout.header
  have eq := w.stable stk m (stk.non_owner (.inl rfl))
  have free : root ∉ laneIds x := by
    obtain ⟨_,_,live,_⟩ := stk.valid
    exact fun n => (lane_away live.graph _ n).1 rfl
  have read : q.lookup root = some (headerRow x) := by
    rw [←pro.mask.keep (fun dp => safe dp.addr),eq,(w.intact List.mem_cons_self free).1,old]
  have head (d : Bool) (f : Loc → ℕ) : DisjointCore.front ((y.lane d).map f) = DisjointCore.front ((x.lane d).map f) := by
    rw [DisjointCore.front,DisjointCore.front,List.head?_map,List.head?_map,(w.terminal d).1]
  have sites (d : Bool) :
      ((Codec.candidate x y ll rr stream).archive d).map SiteData.addr = (x.archive d).map SiteData.addr := by
    change ((x.archive d).map (revise ll rr)).map SiteData.addr = _
    rw [List.map_map];rfl
  have cuts : (Codec.candidate x y ll rr stream).cuts = x.cuts := w.cuts
  have lane : (Codec.candidate x y ll rr stream).lane = y.lane := rfl
  rw [finalHeap,Hull.Window.heap,show win.root = root from pro.rootAt,
    updField_lookup_self _ _ ((pro.sew_free safe).trans read)]
  apply congrArg some
  rw [w.top pro]
  simp only [DisjointCore.headerRow,sites,cuts,lane,head]
  funext j;fin_cases j <;> rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
