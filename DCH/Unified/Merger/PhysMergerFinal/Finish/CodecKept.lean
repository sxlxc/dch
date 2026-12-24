module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOwnerLinks
import Mathlib.Tactic

/-! Archive and cut rows survive the lane substitution and blanking. Only owner pointers can be changed by the subsequent relocation. -/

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

theorem applied_kept {j : Fin 10} {v : Word} (o : Option Refit) (rd : Hull.Field h i j v)
    (hi : 4 ≤ j.val) : Hull.Field (Applied h o) i j v := by
  cases o with
  | none => exact rd
  | some z =>
    unfold Applied Refit.retie
    repeat' first | exact rd | apply Hull.Field.keep _ (Or.inr (by omega))

include w
theorem Repaired.intact (old : i ∈ x.ids root) (off : i ∉ laneIds x) :
    done_.lookup i = h.lookup i ∧ i ∉ y.all.map Loc.addr := by
  obtain ⟨_,z,_⟩ := w.prior
  obtain ⟨data,_,_,_,phase,lane,_⟩ := z.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  obtain ⟨_,_,live,ov⟩ := link.graph
  have mem : i ∈ h := by
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
    exact live.placed.old (Finmap.mem_keys.mp (live.graph.cover.symm ▸ List.mem_toFinset.mpr old))
  have index {v : Loc} (m : v ∈ x.all) := index_off live.view m
  constructor
  · rw [bl.same,link.off packed mem off]
    · obtain ⟨pre,tail,span,_⟩ := link.model.span
      exact fun eq => index (inAll (b:=b) (v:=a.pivot) (by simp [span])) (eq ▸ old)
    intro j hit
    obtain ⟨v,mv,⟨eq,_⟩|⟨eq,_⟩⟩ := reaches live.graph hit
    · exact off (eq ▸ node_key mv)
    exact index mv (eq ▸ old)
  intro new_
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp new_
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  rcases w.parts m with ⟨m,_⟩|⟨_,m⟩
  · exact off (loc_key (inAll m))
  exact link.fresh.1 _ (link.join.patch.loc m) mem

theorem Repaired.old_owner {j : Fin 10} (mask : Compressed y q (dressed ll rr done_))
    (m : o ∈ DisjointCoreFront.owners x)
    (rd : h.lookup o.addr = some row) (field : j = 6 ∨ j = 7) :
    Hull.Field (finalHeap win D I J G u' p q) o.addr j (row j) := by
  obtain ⟨_,_,_,live,_⟩ := w.prepared.inside.layout.physical
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
  have inside : o.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids,own]⟩
  have off : o.addr ∉ laneIds x := fun hit =>
    (archiveOff.old live.graph (List.mem_append_left _ hit)).2 inside
  obtain ⟨same,free⟩ := w.intact (List.mem_cons.mpr (.inr (List.mem_append_right _ inside))) off
  have clear : ¬Deep y o.addr := fun dp => free dp.addr
  have old : Hull.Field done_ o.addr j (row j) := ⟨_,same.trans rd,rfl⟩
  have hi : 4 ≤ j.val := by rcases field with rfl|rfl <;> decide
  have preserved := applied_kept rr (applied_kept ll old hi) hi
  change Hull.Field (dressed ll rr done_) _ _ _ at preserved
  obtain ⟨_,lk,eq⟩ := preserved
  have now : Hull.Field q o.addr j (row j) := ⟨_,(mask.keep clear).symm.trans lk,eq⟩
  rcases field with rfl|rfl <;> exact (now.sew fun _ _ =>
    ⟨.inr (by decide),.inr (by decide)⟩).keep (.inr (by decide))

theorem Repaired.carries (mask : Compressed y q (dressed ll rr done_)) :
    CarriesOwners x h (finalHeap win D I J G u' p q) := by
  intro o m row rd
  obtain ⟨r,lk,a⟩ := w.old_owner mask m rd (.inl rfl) (D:=D) (u':=u')
  obtain ⟨_,get,b⟩ := w.old_owner mask m rd (.inr rfl) (D:=D) (u':=u')
  cases Option.some.inj (get.symm.trans lk)
  exact ⟨r,lk,a,b⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
