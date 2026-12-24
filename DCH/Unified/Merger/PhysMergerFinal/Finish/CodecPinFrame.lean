module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRepaint
import Mathlib.Tactic

/-! The hull update preserves the pin assignment whenever the revised columns agree. -/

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


variable {C E : Columns}
  (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
  (unique : ((Codec.candidate x y ll rr stream).ids root).Nodup)

include pro unique
theorem Candidate.free_pin (m : v ∈ y.all) :
    v.cache ≠ win.root ∧ ∀ e ∈ win.edges (TieBookWrapper.values D J G u') (TieBookWrapper.delivered I J p),
      v.cache ≠ e.2 := by
  let data := candidate x y ll rr stream
  have mv : v ∈ data.all := m
  obtain ⟨free,nd⟩ := List.nodup_cons.mp unique
  constructor
  · intro hit
    apply free
    rw [←pro.rootAt,←hit]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map_of_mem mv))))
  have apart := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1).2.2
  intro e me eq
  apply apart _ _ _ (List.mem_map_of_mem mv) eq.symm
  have sub := List.map_subset (f:=Loc.addr) pro.rim.1
  apply sub
  obtain ⟨_,_,span⟩ := pro.rim.2.2.2.1
  have hit := List.mem_map_of_mem (f:=Prod.snd) me
  rw [Hull.Window.edges,(Hull.ends ..).2] at hit
  rw [span]
  simp at hit ⊢
  tauto

include w
theorem Repaired.assigned (pins : Assigned x τ C h)
    (move : ∀ z ∈ spine x, ∃ z' ∈ spine (Codec.candidate x y ll rr stream),
      z'.addr = z.addr ∧ E.lo z' = C.lo z ∧ E.hi z' = C.hi z ∧ z'.polarity = z.polarity) :
    Assigned (Codec.candidate x y ll rr stream) τ E (finalHeap win D I J G u' p q) := by
  intro v mv row rd
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨r,lk,origin⟩ := w.qpin pro.mask m
  obtain ⟨head,edges⟩ := pro.free_pin unique mv
  have pin : Hull.Field q v.cache 8 (r 8) := ⟨_,lk,rfl⟩
  have after : Hull.Field (finalHeap win D I J G u' p q) v.cache 8 (r 8) :=
    (pin.sew fun e me => ⟨.inr (by decide),.inl (edges e me)⟩).keep (.inl head)
  obtain ⟨_,stored,eq⟩ := after
  cases Option.some.inj (stored.symm.trans rd)
  rw [eq]
  rcases origin with nil|⟨old,t,get,same⟩
  · exact .inl nil
  rw [same]
  rcases pins v (inAll old) t get with nil|⟨active,s,ms,ptr,inside,side⟩
  · exact .inl nil
  obtain ⟨z,mz,addr,low,high,pol⟩ := move s ms
  exact .inr ⟨w.enabled _ active,z,mz,by rw [addr,ptr],by rwa [low,high],by rwa [pol]⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
