module
public import DCH.Unified.Merger.SpineFront.SpliceNames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : Full} {D : Directory}

def slabAndSplice := Routine.seq (main 19) slabAndPack splicePacket
def spliceWork (xs : List Point) := packetWork xs + 1 + 44

theorem slabAndSplice_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G false)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) false xs) :
    ∃ t mid m owned ext before patch g x data a lo hi rows l r vs idx e u',
      let gone := obsolete x b a lo hi false xs
      slabAndSplice.Runs s t (spliceWork xs) (C_spine * volume I + 4*xs.length + 1 + f.keys.card) ∧
      PostSlab root I J K G u b false p xs h f (low mid) owned before x a lo hi rows l r ∧
      DroppedCut root x b gone before g ∧ patch.Disjoint g ∧ PivotCells a idx g ∧
      ext = linked (patch ∪ stripped a idx g) (pins lo) (pins hi) e ∧
      Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧
      patch.Disjoint before ∧ PacketReady x a lo hi xs patch vs m ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e ∧
      LaneNames I J G b false p xs u u' x a lo hi ext ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      WindowQueue.Rows t.heap (rows.map Prod.snd) ∧
      (∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z) ∧
      t.size + 4 + 3 * gone.card = s.size + 4*xs.length ∧
      spliceWork xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + spliceWork xs ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨m,mid,y,owned,before,patch,g,x,data,a,lo,hi,rows,l,r,vs,run,post,step,_,_,apart,
    fresh,ready,model,sv,hd,cand,_,_,sz,_,exact_⟩ := slabAndPack_runs rep edit sp ptr top dir pkt
  obtain ⟨t,idx,e,go,out,sep,size,reg,ends,cells⟩ :=
    post.splice step cand ready (rows_disjoint_union_left.mp apart).1
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [out.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  have bankEq : bank (core t) = bank (core m) :=
    funext fun j => reg (Fin.natAdd 124 j) (.inr (by simp;omega))
  refine ⟨t,mid,m,owned,_,before,patch,g,x,data,a,lo,hi,rows,l,r,vs,idx,e,patchName I u false vs,
    (Routine.seq_runs (main 19) run go).mono le_rfl (max_le le_rfl run.output_size),
    post,step.change,rows_disjoint_comm (rows_disjoint_union_right.mp step.apart).1,cells,rfl,out,sep,fresh,ready,model,ends,post.splice_names edit step.change cells ready,
    sv.keep (fun i n => reg (Fin.castAdd 16 i) (.inr n)),(reg 1 (by decide)).trans hd,
    bankEq.symm ▸ cand,Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m)),
    fun z m => RetireQueue.move_closed (div.closed z m) fun i n => read _ (List.mem_flatMap.mpr
      ⟨_,m,n⟩),by rw [size,sz],?_,exact_⟩
  rw [Nat.add_assoc,div.reserve,Nat.add_comm]

end DCH.Unified.Merger.SpineFront
