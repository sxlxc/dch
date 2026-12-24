module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLocators
import Mathlib.Tactic

/-! The raw logical heap has complete locator links and payloads. Masking and disconnection preserve all non-marker reads. -/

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
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

include w
theorem Linked.payload (m : v ∈ y.lane d) :
    PayloadAt (laneHeap a (tab a.pivot) h patch lo hi e) d v := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  obtain ⟨_,ready,_⟩ := w.packet
  have join := w.join
  rcases w.parts m with ⟨m,ne⟩|⟨rfl,m⟩
  · have mv := inAll m
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    obtain ⟨_,lk,_⟩ := (join.old.stored v rem).1
    have mc := Finmap.mem_of_lookup_eq_some lk
    have avoid {z : Loc} (mz : z ∈ remaining x a.pivot) : Avoids v.cache (pins z) :=
      let mem := (mem_remaining.mp mz).1
      ⟨(live.graph.separate mem mv).1.symm,(node_apart live.graph mv mem).2⟩
    have fresh (z) (mz : z ∈ vs) : Avoids v.cache (pins z) := join.old_away mc mz
    have free : v.cache ∉ patch := fun hit => join.dis _ hit mc
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mc
    unfold PayloadAt
    rw [laneHeap,join.ends.away (avoid join.left) (avoid join.right) fresh,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne mc.1,
      Finmap.lookup_erase_ne mc.2.1,Finmap.lookup_erase_ne mc.2.2.1,Finmap.lookup_erase_ne mc.2.2.2.1]
    exact old_payload live.view ov m
  obtain ⟨sd,virt,lk⟩ := ready.pointers.info v m
  have mc := Finmap.mem_of_lookup_eq_some lk
  refine ⟨sd.trans w.inside.plan.side,virt,_,?_,fun _ _ => rfl⟩
  rw [laneHeap,join.ends.away (join.new_away mc join.left) (join.new_away mc join.right)
    (ready.avoid m)]
  exact TieBookWrapper.leftRead lk

theorem Linked.rows (d : Bool) (nd : ((y.lane d).map Loc.node).Nodup) :
    FullLanes (laneHeap a (tab a.pivot) h patch lo hi e) d (y.lane d) := by
  constructor
  · apply nd.of_map.map_on
    intro v mv u mu eq
    obtain ⟨_,lk,_,_,a,_⟩ := w.metadata mv
    obtain ⟨_,rd,_,_,b,_⟩ := w.metadata mu
    change v.addr = u.addr at eq
    rw [eq] at lk
    cases Option.some.inj (lk.symm.trans rd)
    exact List.inj_on_of_nodup_map nd mv mu (Word.ptr.inj (a.symm.trans b))
  intro i hi
  have m := List.getElem_mem (l:=y.lane d) hi
  obtain ⟨side,virt,_,cache,fields⟩ := w.payload m
  obtain ⟨_,rd,base,direction,node,key⟩ := w.metadata m
  obtain ⟨⟨_,cl,ptr⟩,_,⟨_,lk,_,cut⟩,_⟩ := w.join.live (w.source m)
  obtain ⟨_,read,n,p⟩ := (w.links d).atIndex i hi
  cases Option.some.inj (read.symm.trans rd)
  cases Option.some.inj (lk.symm.trans rd)
  cases Option.some.inj (cl.symm.trans cache)
  exact ⟨side,virt,⟨_,rd,base,n,key,p,direction,node,cut⟩,_,cache,fields,ptr⟩

theorem Linked.unwritten (mv : v ∈ y.lane d)
    (bl : Blanked final done_ (damageMask x a.pivot false tab ws)) :
    done_.lookup v.addr = final.lookup v.addr ∧ done_.lookup v.cache = final.lookup v.cache := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  have old {i j} (hit : damageMask x a.pivot false tab ws i j) : i ∈ h := by
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
    obtain ⟨u,mu,⟨rfl,_⟩|⟨rfl,_⟩⟩ := reaches live.graph hit
    · exact live.placed.old (lane_base live.view (node_key mu))
    exact Finmap.mem_of_lookup_eq_some (live.placed.rows _ (List.mem_toFinset.mpr mu))
  rcases w.parts mv with ⟨m,_⟩|⟨_,m⟩
  · exact ⟨bl.same fun _ hit => (writes_off live.view (reaches live.graph hit)).2.2.2
      (List.mem_map_of_mem (inAll m)),
      bl.same fun _ hit => (writes_off live.view (reaches live.graph hit)).2.2.1
      (List.mem_map_of_mem (inAll m))⟩
  obtain ⟨_,rd,_⟩ := (w.join.patch _ m).1
  exact ⟨bl.same fun _ hit => w.fresh.1 _ (w.join.patch.loc m) (old hit),
    bl.same fun _ hit => w.fresh.1 _ (Finmap.mem_of_lookup_eq_some rd) (old hit)⟩

theorem Linked.marks (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final)
    (bl : Blanked final done_ (damageMask x a.pivot false tab ws))
    (mv : v ∈ y.lane d) :
    ∃ row, done_.lookup v.addr = some row ∧ row 4 = TieBookWrapper.bit d := by
  obtain ⟨_,rd,_,tag,_⟩ := w.metadata mv
  exact ⟨_,(w.unwritten mv bl).1.trans (mask.read rd),(compress_other (by decide)).trans tag⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
