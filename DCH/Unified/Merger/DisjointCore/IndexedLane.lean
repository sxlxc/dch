module
public import DCH.Unified.Merger.DisjointCore.LaneFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

open TaggedBridgeSearch
open MergerReplace.Search (atAddr model)

def indexed (b : Bool) : Code :=
  .seq 8 (build b) (.seq 8 buildSearch (rRead 10 7 0))

structure Indexed (d : Directory) (I : Inputs) (b : Bool) (f h : Heap) (l n : Word) : Prop where
  parts : ∃ (vs : List Loc) (ads : List ℕ) (a z g : Heap),
    vs.map Loc.point = source I ∅ b ∧ (vs.map Loc.addr).Nodup ∧
    ads.Nodup ∧ ads.length = vs.length ∧ l = first vs ∧ n = front ads ∧
    Split h g (z ∪ f) ∧ z.Disjoint f ∧ a.Disjoint f ∧ a.keys = z.keys ∧
    Back d b a .nil vs.reverse ∧ Relink.Installed (a ∪ f) (z ∪ f) (vs.map Loc.addr) ads ∧
    locators.owns l z ∧ search.owns n g ∧
    PtrChainTagged h (atAddr ads) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
      ⟨model (source I ∅ b),fun _ _ => none⟩

theorem source_length (I : Inputs) (b : Bool) :
    (source I ∅ b).length = (I.side b).length + 4 := by
  cases b <;> simp [source,wrap,Inputs.side]

private theorem head_link {I : Inputs} {ads : List ℕ} (len : ads.length = vs.length)
    (pts : vs.map Loc.point = source I ∅ b)
    (path : PtrChainTagged h (atAddr ads) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
      ⟨model (vs.map Loc.point),fun _ _ => none⟩) :
    ∃ i r, front ads = .ptr i ∧ h.lookup i = some r ∧ r 7 = first vs := by
  have pos := source_length I b
  rw [← pts,List.length_map] at pos
  have lk := path.nodeRow 0 (show 0 < (vs.map Loc.point).length by simp;omega)
  refine ⟨_,_,?_,lk,?_⟩
  · cases ads with
    | nil => simp at len;omega
    | cons => rfl
  change Word.ptr (atAddr (vs.map Loc.addr) 0) = _
  cases vs with
  | nil => simp at pos
  | cons => rfl

theorem indexed_runs (d : Directory) (I : Inputs) (b : Bool) (s : Mem) (ids : List ℕ)
    (dir : DirStored10 d s.heap I.points) (pkt : Packet10 d s.heap (s.reg 0) (I.side b) ids) :
    ∃ t, (indexed b).Runs s t (87*(I.side b).length+364) (s.size+3*(I.side b).length+13) ∧
      Indexed d I b s.heap t.heap (t.reg 0) (t.reg 10) := by
  obtain ⟨u,a,vs,one,part,back,pts,prep,nd,top,_⟩ := build_runs d I b s ids dir pkt
  obtain ⟨q,k,g,ads,two,heap,sep,ed,head,uniq,len,own,path⟩ := buildSearch_runs prep nd top
  obtain ⟨z,split,live,keys⟩ := frame part back ed
  obtain ⟨i,r,cur,read,link⟩ := head_link len pts path
  have call := rRead_runs q 10 7 0 (head.trans cur) read
  have sz := one.output_size
  have sz' := two.output_size
  have vl := source_length I b
  rw [← pts,List.length_map] at vl
  rw [part.eq,split.eq] at ed
  rw [pts] at path
  have final : Split q.heap g (z ∪ s.heap) :=
    ⟨heap.trans ((rows_union_comm sep).trans (by rw [split.eq])),
      by rw [← split.eq];exact rows_disjoint_comm sep⟩
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two call)).mono (by omega) (by omega),
    ⟨vs,ads,a,z,g,pts,nd,uniq,len,?_,?_,final,split.sep,part.sep,keys.symm,back,ed,?_,?_,path⟩⟩
  all_goals simp +decide [Store.put,link,head,live] at own ⊢
  exact own

end InitLane

end DCH.Unified.Merger.DisjointCore
