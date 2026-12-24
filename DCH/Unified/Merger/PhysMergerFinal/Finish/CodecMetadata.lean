module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOverlay
import Mathlib.Tactic

/-! Cache entries retain their original metadata through the splice. All other rows outside the lane retain their exact previous bytes unless a bridge was retargeted. -/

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

theorem Stock.cache_ip (m : v ∈ y.all) :
    v.cache ≠ root ∧ v.cache ∉ y.all.map Loc.addr := by
  have nd := stk.unique (ll:=none) (rr:=none) (stream:=[])
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  exact ⟨fun e => nd.1 (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (e ▸ List.mem_map_of_mem m))))),
    fun hit => nd.2.1.1.1.2.2 _ hit _ (List.mem_map_of_mem m) rfl⟩

omit stk in
theorem Stock.in_lane (m : i ∈ laneIds y) :
    i ∈ (candidate x y ll rr stream).ids root :=
  List.mem_cons.mpr (.inr (List.mem_append_left _ (List.mem_append_left _ m)))

include w pro
theorem Repaired.cache (mv : v ∈ y.all) :
    ∃ r, (finalHeap win D I J G u' p q).lookup v.cache = some r ∧
      GraphRows.rewind (Codec.candidate x y ll rr stream) v.cache r = cached v := by
  have mc := cache_key mv
  obtain ⟨head,off⟩ := stk.cache_ip mv
  have ids := Stock.in_lane (x:=x) (root:=root) (ll:=ll) (rr:=rr) (stream:=stream) mc
  have unique := stk.unique (ll:=ll) (rr:=rr) (stream:=stream)
  have same := (pro.outside off head).trans (w.stable stk ids (stk.non_owner (.inr mc)))
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
  obtain ⟨_,z,_⟩ := w.prior
  obtain ⟨old,_,_,_,phase,lane,_⟩ := z.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  have free : ¬Deep old v.cache := by
    have eq : old.all = y.all := by rw [Data.all,Data.all,lane]
    exact fun deep => off (eq ▸ deep.addr)
  have oldMem : v ∈ old.lane d := by rw [←lane];exact m
  have orig := (same.trans (link.unwritten oldMem bl).2).trans (packed.keep free)
  rw [orig]
  rcases w.parts m with ⟨m,ne⟩|⟨_,m⟩
  · obtain ⟨_,_,live,ov⟩ := stk.valid
    obtain ⟨r,lk,rd⟩ := link.preserveCache m ne
    obtain ⟨_,get,eq⟩ := prior_read live ov (live.placed.cache _ (List.mem_toFinset.mpr (inAll m)))
    cases Option.some.inj (get.symm.trans rd)
    refine ⟨r,lk,?_⟩
    rw [rewind_cache unique mv]
    rwa [rewind_cache live.graph.unique (inAll m)] at eq
  have join := link.join
  obtain ⟨_,ready,_⟩ := link.packet
  obtain ⟨_,_,lk⟩ := ready.pointers.info v m
  have mem := Finmap.mem_of_lookup_eq_some lk
  refine ⟨cacheRow v,?_,?_⟩
  · rw [laneHeap,join.ends.away (join.new_away mem join.left) (join.new_away mem join.right)
      (ready.avoid m)]
    exact TieBookWrapper.leftRead lk
  rw [rewind_cache unique mv,cached,(link.birth v m).1]
  funext j;fin_cases j <;> rfl

theorem Repaired.ptr (mv : v ∈ y.all) : ∃ r, (finalHeap win D I J G u' p q).lookup v.addr = some r ∧
    r 6 = .ptr (tab v).addr := by
  obtain ⟨_,rd,ptr⟩ := stk.loc mv
  have lk := (w.stable stk (Stock.in_lane (x:=x) (root:=root) (ll:=ll) (rr:=rr) (stream:=stream) (loc_key mv))
    (stk.non_owner (.inr (loc_key mv)))).trans rd
  obtain ⟨_,get⟩ := Finmap.mem_iff.mp (pro.mask.mem.mp (Finmap.mem_of_lookup_eq_some lk))
  cases Option.some.inj (lk.symm.trans (pro.mask.read get))
  have keep : Hull.Field q v.addr 6 (.ptr (tab v).addr) :=
    ⟨_,get,(compress_other (by decide)).symm.trans ptr⟩
  exact (keep.sew (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).keep (.inr (by decide))

theorem Repaired.raw (tbl : Table y tab seat os (dressed ll rr done_)) :
    GraphRows.Raw (Codec.candidate x y ll rr stream) root seat (finalHeap win D I J G u' p q) := by
  have eq : (Codec.candidate x y ll rr stream).liveIds root seat =
      (Codec.candidate x y ll rr stream).liveIds root tab := by
    simp only [Data.liveIds,tbl.addr]
  refine ⟨by rw [eq];exact (stk.domain ..).1,by rw [eq];exact stk.final pro.mask,
    w.header pro stk,fun _ m => stk.records pro tbl m,?_,fun _ m => w.cache pro stk m⟩
  intro v mv
  rw [tbl.addr]
  exact w.ptr pro stk mv

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
