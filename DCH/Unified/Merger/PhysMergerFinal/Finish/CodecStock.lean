module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecAllocated
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLinkedIndex
import Mathlib.Tactic

/-! A single table describes all incident cells throughout the deep edit. Subsequent stages change their contents but never their addresses. -/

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
variable {tab₀ : IncidentTable}

structure Stock (x y : Data) (root : ℕ) (old done_ : Heap) (a : Anchors) (lo hi : Loc)
    (vs : List Loc) (tab tab₀ : IncidentTable) : Prop where
  valid : ∃ base outer, LiveGraph x root base outer tab₀ ∧ SpineOverlay x outer old
  old : ∀ v ∈ x.all, tab v = tab₀ v
  new : ∀ v ∈ vs, tab v = IncidentRec.blank (tab v).addr
  domain : ∀ ll rr stream,
    let data := candidate x y ll rr stream
    (data.liveIds root tab).Nodup ∧ done_.keys = (data.liveIds root tab).toFinset
  trace : ∃ raw packed ws,
    Compressed y raw packed ∧
    Blanked packed done_ (damageMask x a.pivot false tab₀ ws) ∧
    Snapshot x lo a.pivot hi root ws ∧
    (∀ d, FullLanes raw d (y.lane d)) ∧
    ∀ v ∈ y.all, IndexedLoc raw v (tab v) ∧
      done_.lookup v.addr = packed.lookup v.addr ∧ done_.lookup v.cache = packed.lookup v.cache

include w in
theorem Repaired.stock :
    ∃ tab tab₀, Stock x y root h done_ a lo hi vs tab tab₀ := by
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨old,tab₀,patch,e,phase,lane,cuts⟩ := survey.phase
  obtain ⟨_,_,⟨_,snap,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  obtain ⟨_,ready,_⟩ := link.packet
  obtain ⟨table,pt⟩ := patch_table ready
  refine ⟨mix vs tab₀ table,tab₀,link.graph,?_,?_,?_,?_⟩
  · exact fun v m => by simp [mix,link.apart m]
  · intro v m
    rw [mix,ite_eq_left m]
    exact pt.blank _ m
  · intro l r stream
    have eq : Codec.candidate x y l r stream = {Codec.candidate x old l r stream with jump := y.jump} := by
      simp only [Codec.candidate,lane,cuts]
    rw [eq,bl.keys,packed.keys]
    exact link.allocated pt l r stream
  refine ⟨laneHeap a (tab₀ a.pivot) h patch lo hi e,_,_,?_,bl,snap,?_,?_⟩
  · have same : Deep y = Deep old := by unfold Deep;rw [lane]
    rw [Compressed,same]
    exact packed
  · intro d
    have nd := TaggedLane.Tagged.nd (xs:=y.lane d) (survey.ready.guard.1 d)
    rw [lane] at nd ⊢
    exact link.rows _ nd
  intro v mv
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
  rw [lane] at m
  exact ⟨link.indexed pt m,link.unwritten m bl⟩

variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Stock.unique : ((candidate x y ll rr stream).ids root).Nodup :=
  (List.nodup_append.mp (stk.domain ll rr stream).1).1

theorem Stock.final (mask : Compressed y q (dressed ll rr done_)) :
    (finalHeap win D I J G u' p q).keys =
      ((candidate x y ll rr stream).liveIds root tab).toFinset := by
  rw [finalHeap,Hull.Window.heap,updField_keys,Hull.domain,←mask.keys,dressed_keys]
  exact (stk.domain ..).2

theorem Stock.index_inj {z : Loc} (m : v ∈ y.all) (n : z ∈ y.all)
    (eq : (tab v).addr = (tab z).addr) : v = z := by
  have nd := (List.nodup_append.mp (stk.domain none none []).1).2.1
  exact List.inj_on_of_nodup_map nd m n eq

theorem Stock.off_index (m : v ∈ y.all) :
    (tab v).addr ∉ (candidate x y ll rr stream).ids root := by
  have nd := (List.nodup_append.mp (stk.domain ll rr stream).1).2.2
  exact fun hit => nd _ hit _ (List.mem_map_of_mem m) rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
