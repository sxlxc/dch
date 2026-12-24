module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePreserved
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCaller
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

open SpineCore.Init Overlay Extract
variable {J A : Inputs} {K : Finset Point} {name : Name} {τ : Params}
  {C D : SpineCore.Columns}

variable {f q : Heap}

def Framed (J : Inputs) (K : Finset Point) (name : Name) (root : ℕ) (f : Heap) (x : Data) (h : Heap) :=
  ∃ q, Split h q f ∧ Ready J K name root x q

theorem framed (J : Inputs) (K : Finset Point) (name : Name) (root : ℕ) (f : Heap) :
    Preserved (fun τ => painted τ J K) root (Framed J K name root f) := by
  constructor
  · rintro x h ⟨_,_,r⟩
    exact (preserved J K name root).facts r
  rintro x h g t gone dst j pre vs tail ⟨q,sp,r⟩ span _ eligible p safe geo
  obtain ⟨_,_,_,live,ov⟩ := r.graph
  have sub : vs ⊆ x.lane j.lane := by intro v mv;simp [span,mv]
  obtain ⟨frame,next⟩ := Restrict.local_step (job:=j) p sp (raw_of_graph live ov r.top) sub
  exact ⟨_,frame,r.step span eligible next safe geo⟩

theorem Ready.frame_mask (r : Ready J K name root x h) (off : h.Disjoint f) :
    Compressed x f f := by
  obtain ⟨_,_,_,live,ov⟩ := r.graph
  have raw := raw_of_graph live ov r.top
  constructor
  intro i
  cases rd : f.lookup i with
  | none => rfl
  | some row =>
    have neg : ¬Deep x i := by
      intro deep
      obtain ⟨v,mv,rfl,_⟩ := deep.loc
      exact off _ (raw.live (.tail _ (locBody (addrLoc mv)))) (Finmap.mem_of_lookup_eq_some rd)
    simp [compress,neg]

theorem Ready.extend (r : Ready J K name root x h) (sp : Split k g f)
    (mask : Compressed x h g) :
    Framed J K name root f x (h ∪ f) ∧ Compressed x (h ∪ f) k := by
  have sep : h.Disjoint f := fun _ m => sp.sep _ (mask.mem.mpr m)
  exact ⟨⟨_,⟨rfl,sep⟩,r⟩,sp.eq ▸ mask.merge (r.frame_mask sep)⟩

theorem Framed.extract (r : Framed J K name root f x h) (mask : Compressed x h k) :
    ∃ q g, Ready J K name root x q ∧ Compressed x q g ∧ Split k g f := by
  obtain ⟨q,sp,ready⟩ := r
  have sep : (Restrict.part f k).Disjoint f := fun _ n m => Restrict.missing m n
  have local_ := Restrict.packed (f:=f) mask
  rw [Restrict.eq sp] at local_
  have whole := local_.merge (ready.frame_mask sp.sep)
  rw [←sp.eq] at whole
  exact ⟨q,_,ready,local_,mask.unique whole,sep⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
