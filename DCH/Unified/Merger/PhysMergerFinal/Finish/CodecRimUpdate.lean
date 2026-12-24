module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRimOrigin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RimLinks
import Mathlib.Tactic

/-! The actual hull pointers of the prior graph and the new packet determine the two public links of every updated locator. -/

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

theorem mask_rim {before after : Heap} (pre : Packed (Deep x) before h)
    (post : Packed (Deep y) after g) (same : g.lookup i = h.lookup i)
    (keep : j ≠ 7) {w : Word} (rd : Hull.Field before i j w) :
    Hull.Field after i j w := by
  obtain ⟨_,lk,eq⟩ := rd
  have hit := same.trans (pre.read lk)
  rw [post.lookup] at hit
  obtain ⟨_,get,addr⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨_,get,(compress_other keep).symm.trans
    ((congrFun addr j).trans ((compress_other keep).trans eq))⟩

theorem hull_simple (logic : Logical x I K u) (nd : (x.ids root).Nodup)
    (sub : x.hull ⊆ x.all) : (x.hull.map Loc.addr).Nodup := by
  obtain ⟨τ,cert⟩ := logic.cert.exists
  have simple : (x.hull.map (Loc.eval τ)).Nodup := by
    rw [cert.hull]
    exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  exact (simple.of_map _).map_on (fun _ n _ m => List.inj_on_of_nodup_map nd.2.1.1.1.1
    (sub n) (sub m))

include w pro stk
theorem Repaired.before_rim (m : v ∈ y.lane d) : PriorRim x (u p) v q := by
  obtain ⟨_,z,_⟩ := w.prior
  obtain ⟨old,_,_,_,phase,lane,_⟩ := z.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  have mv := loc_key (inAll m)
  have ids := Stock.in_lane (x:=x) (root:=root) (ll:=ll) (rr:=rr) (stream:=stream) mv
  have oldMem : v ∈ old.lane d := by rw [←lane]; exact m
  have same := (w.stable stk ids (stk.non_owner (.inr mv))).trans (link.unwritten oldMem bl).1
  obtain ⟨l,r,old,lft,rgt⟩ := link.priorRim oldMem
  exact ⟨_,_,old,mask_rim packed pro.mask same (by decide) lft,
    mask_rim packed pro.mask same (by decide) rgt⟩

theorem Repaired.after_rim (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (m : v ∈ y.lane d) :
    ∃ l r, (Codec.candidate x y ll rr stream).hullLinks v l r ∧
      Hull.Field (finalHeap win D I J G u' p q) v.addr 8 l ∧
      Hull.Field (finalHeap win D I J G u' p q) v.addr 9 r := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  obtain ⟨l,r,past,left,right⟩ := w.before_rim pro stk m
  have sub := pro.rim.2.2.2.1.sublist
  have nd := hull_simple logic stk.unique pro.rim.1
  refine IndexedHull.splice_links ⟨nd.sublist sub,?_⟩ pro.rim w.window.old live.graph.simple nd
    ?_ past left right
  · intro i mi
    have pos : i ∈ y.all.map Loc.addr := (List.map_subset (f:=Loc.addr) pro.rim.1) (sub.subset mi)
    rw [←pro.mask.keys,dressed_keys,(stk.domain ll rr stream).2]
    exact List.mem_toFinset.mpr (List.mem_append_left _ (Stock.in_lane
      (List.mem_append_left _ (List.mem_append_left _ pos))))
  · rw [pro.rootAt]
    exact fun e => stk.root_free (e ▸ List.mem_map_of_mem (inAll m))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
