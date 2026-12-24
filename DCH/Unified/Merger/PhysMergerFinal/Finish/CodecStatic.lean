module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStored
import Mathlib.Tactic

/-! Creation packs the locator marks once. Reclamation expands them once
and then invokes the certified spine and core sweeps. -/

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

open TieBookWrapper (volume values Returned)
open DCH.JoinDelete.Physical (Directory)
variable {P : Invariant} {D E : Directory} {k : ℕ}

def rate (P : Invariant) := max (C_spine_create + 180 + P.pricing.deposit) (C_spine + 20)

def create : Routine R_core 10 :=
  .seq ⟨8,by have := hregs;omega⟩ createSpineCoreRoutine (inCore (both true))

def reclaim : Routine R_core 10 :=
  .seq ⟨8,by have := hregs;omega⟩ (inCore (both false)) reclaimSpineCoreRoutine

theorem create_run (P : Invariant) (D : Directory) (I : Inputs) (s : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (dir : DirStored10 D f I.points)
    (left : Packet10 D f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 D f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t root u k g n, create.Runs s t n (rate P * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧ Stored P D root I ∅ u k g ∧
      Returned (values D I ∅ u) t.heap g f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      n+k ≤ rate P * volume I := by
  obtain ⟨mid,root,u,k,h,w,first,ptr,rep,ret,price,x,layout,ends,fresh,vacant,nil,clean,firm,graph⟩ :=
    SpineFront.createSpineCore_at D I s f a b legal heap dir left right na nb
  have lay : HistoricalLayout x root I ∅ u h := ⟨layout.physical,layout.logical,layout.header⟩
  have fee : k = charge I x := by obtain ⟨_,_,_,_,_,_,eq,_⟩ := graph;exact eq
  have ready : FundedAt P D root I ∅ u (P.pricing.balance I ∅ x) h x :=
    ⟨fee ▸ graph,TipHistory.of_chords lay.logical ends,P.start lay.logical ends fresh vacant nil clean firm,rfl⟩
  have tags := TaggedCuts.of_chords lay.logical ends
  have rows := of_layout lay tags
  obtain ⟨aux,eq,ab,hf,_⟩ := ret.parts
  have split := ((show Split mid.heap aux (h ∪ f) from ⟨eq,ab⟩).swap hf).1
  obtain ⟨y,scan,packed,keep⟩ := encode_run (s:=small mid) (rows.frame split) ptr
  obtain ⟨t,last,rfl⟩ := inCore_runs scan
  obtain ⟨g,mask⟩ := Packed.exists_heap (Deep x) h
  have bound := Nat.mul_le_mul_right (volume I) (le_max_left (C_spine_create+180+P.pricing.deposit) (C_spine+20))
  rw [Nat.add_mul,Nat.add_mul] at bound
  have run := Routine.seq_runs ⟨8,by have := hregs;omega⟩ first last
  have memory : (small mid).size ≤ C_spine_create * volume I + f.keys.card := first.output_size
  refine ⟨t,root,u,_,g,_,run.mono le_rfl (by unfold rate;omega),
    keep.2.trans ptr,⟨x,h,ready,lay,tags,mask⟩,?_,?_⟩
  · change Returned _ _ _ _ ((small t).reg 0) _
    rw [keep.1];exact lift_mask rows mask ret packed
  have budget := P.pricing.initial I legal x
  have := amount_volume lay
  unfold rate;omega

theorem reclaim_run (s : Store R_core 10) (f : Heap)
    (rep : Stored P D root I K u k g) (heap : s.heap = g ∪ f) (sep : g.Disjoint f)
    (top : s.reg ⟨9,by have := hregs;omega⟩ = .ptr root) :
    ∃ t w, reclaim.Runs s t w s.size ∧ t.heap = f ∧ w ≤ rate P * (1 + g.keys.card) := by
  obtain ⟨x,h,ready,lay,ends,mask⟩ := rep.layout
  have rows := of_layout lay ends
  have dis : h.Disjoint f := fun i mi => sep i (mask.mem.mpr mi)
  have packed : Compressed x (h ∪ f) s.heap := by rw [heap];exact frame_mask rows mask dis
  obtain ⟨y,scan,eq,keep⟩ := decode_run (s:=small s) (rows.frame ⟨rfl,dis⟩) top packed
  obtain ⟨mid,first,rfl⟩ := inCore_runs scan
  obtain ⟨t,n,last,out,price⟩ := reclaimSpineCore_runs mid f ready.rep eq dis (keep.2.trans top)
  have run := Routine.seq_runs ⟨8,by have := hregs;omega⟩ first last
  have sz : mid.size ≤ s.size := first.output_size
  refine ⟨t,_,run.mono le_rfl (max_le le_rfl sz),out,?_⟩
  rw [mask.keys]
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [Nat.add_mul]
  have := amount_keys lay
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
