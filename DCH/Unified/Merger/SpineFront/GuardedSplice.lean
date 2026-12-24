module
public import DCH.Unified.Merger.SpineFront.Repair
public import DCH.Unified.Merger.SpineFront.EditGuards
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

def slabSpliceAndPin := Routine.seq (main 19) slabAndPack repairPacket
def guardWork (xs : List Point) := packetWork xs + 1 + (54*xs.length+167)

theorem slabSpliceAndPin_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G false)
    (guards : EditGuardsAt x root u h I J K G b false p xs)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) false xs) :
    ∃ t mid m owned ext before patch g data a lo hi rows l r vs idx e u',
      let gone := obsolete x b a lo hi false xs
      slabSpliceAndPin.Runs s t (guardWork xs) (C_spine * volume I + 4*xs.length + 1 + f.keys.card) ∧
      PostSlab root I J K G u b false p xs h f (low mid) owned before x a lo hi rows l r ∧
      DroppedCut root x b gone before g ∧ patch.Disjoint g ∧ PivotCells a idx g ∧
      ext = Passage.complete (spliced patch a idx g lo hi e) lo a.pivot hi vs ∧
      SurvivingCutPins data ext ∧
      Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧
      patch.Disjoint before ∧ PacketBases D vs ∧ PacketReady x a lo hi xs patch vs m ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e ∧
      LaneNames I J G b false p xs u u' x a lo hi ext ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      WindowQueue.Rows t.heap (rows.map Prod.snd) ∧
      (∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z) ∧
      (core t).reg 119 = .scalar (if packetAlive x b a false xs then 1 else 0) ∧
      t.size + 4 + 3 * gone.card = s.size + 4*xs.length ∧
      guardWork xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + guardWork xs ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨m,mid,y,owned,before,patch,g,data,a,lo,hi,rows,l,r,vs,run,post,step,_,_,apart,
    fresh,bases,ready,model,sv,hd,cand,_,_,sz,_,exact_⟩ := slabAndPack_runs_at at_ edit sp ptr top dir pkt
  obtain ⟨t,idx,e,go,out,sep,size,reg,pins,names,flag,cells,ends⟩ :=
    model.repair post (rows_disjoint_comm (rows_disjoint_union_right.mp step.apart).1) ready edit step cand
      (rows_disjoint_union_left.mp apart).1 (guards post model (by rw [ready.points,(post.plan edit).side]) ready.marked)
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [out.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  have bankEq : bank (core t) = bank (core m) :=
    funext fun j => reg (Fin.natAdd 124 j) (.inr (by simp;omega)) (.inr (by simp;omega))
  refine ⟨t,mid,m,owned,_,before,patch,g,data,a,lo,hi,rows,l,r,vs,idx,e,patchName I u false vs,
    (Routine.seq_runs (main 19) run go).mono le_rfl (max_le le_rfl run.output_size),
    post,step.change,rows_disjoint_comm (rows_disjoint_union_right.mp step.apart).1,cells,rfl,pins,out,sep,fresh,bases,ready,model,ends,names,
    ?_,(reg 1 (by decide) (by decide)).trans hd,
    bankEq.symm ▸ cand,Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m)),
    fun z m => RetireQueue.move_closed (div.closed z m) fun i n => read _ (List.mem_flatMap.mpr
      ⟨_,m,n⟩),flag.trans (by rw [←(post.plan edit).side];exact ready.flag),by rw [size,sz],?_,exact_⟩
  · have same (i : Fin 124) (lo : 4 < i.val) (hi : i.val < 104) :
        (low (core t)).reg i = (low (core m)).reg i :=
      reg (Fin.castAdd 16 i) (.inl hi) (.inr lo)
    refine ⟨(same 31 (by decide) (by decide)).trans sv.rootPtr,
      (same 7 (by decide) (by decide)).trans sv.before,(same 6 (by decide) (by decide)).trans sv.after,?_⟩
    rw [←sv.data]
    apply List.map_congr_left
    intro j _
    simp only [readSlot,same (dst j) (by simp [dst];omega) (by simp [dst];omega),
      same (west j) (by simp [west];omega) (by simp [west];omega),
      same (east j) (by simp [east];omega) (by simp [east];omega)]
  rw [Nat.add_assoc,div.reserve,Nat.add_comm]

theorem slabSpliceAndPin_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G false)
    (guards : EditGuards root u h I J K G b false p xs)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) false xs) :
    ∃ t mid m owned ext before patch g x data a lo hi rows l r vs idx e u',
      let gone := obsolete x b a lo hi false xs
      slabSpliceAndPin.Runs s t (guardWork xs) (C_spine * volume I + 4*xs.length + 1 + f.keys.card) ∧
      PostSlab root I J K G u b false p xs h f (low mid) owned before x a lo hi rows l r ∧
      DroppedCut root x b gone before g ∧ patch.Disjoint g ∧ PivotCells a idx g ∧
      ext = Passage.complete (spliced patch a idx g lo hi e) lo a.pivot hi vs ∧
      SurvivingCutPins data ext ∧
      Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧
      patch.Disjoint before ∧ PacketReady x a lo hi xs patch vs m ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e ∧
      LaneNames I J G b false p xs u u' x a lo hi ext ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi (s.reg (main 1)) ∧
      WindowQueue.Rows t.heap (rows.map Prod.snd) ∧
      (∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z) ∧
      (core t).reg 119 = .scalar (if packetAlive x b a false xs then 1 else 0) ∧
      t.size + 4 + 3 * gone.card = s.size + 4*xs.length ∧
      guardWork xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) = x.reserve + guardWork xs ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,mid,m,owned,ext,before,patch,g,rest⟩ := slabSpliceAndPin_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  obtain ⟨data,a,lo,hi,rows,l,r,vs,idx,e,u',run,post,drop,dis,cells,eq,pins,part,sep,fresh,_,more⟩ := rest
  exact ⟨t,mid,m,owned,ext,before,patch,g,x,data,a,lo,hi,rows,l,r,vs,idx,e,u',run,post,drop,dis,
    cells,eq,pins,part,sep,fresh,more⟩

end DCH.Unified.Merger.SpineFront
